import Lean.Replay
import Lean.CoreM

/-!
Replay the proof project's compiled declarations, including private helpers,
in a kernel environment containing only its external dependencies. Run
`lake env lean -j1 --run tools/Replay.lean` after building the project.
Append `--dependencies` to save the project edges for check_dependencies.py.
-/

open Lean

/-- The project has one module for each top-level Lean file. -/
def projectNames : IO NameSet := do
  let mut names : NameSet := {}
  for entry in ← System.FilePath.readDir "." do
    if entry.path.extension == some "lean" then
      let some stem := entry.path.fileStem | throw <| IO.userError "No module name"
      names := names.insert stem.toName
  unless names.contains `GraphClustering do
    throw <| IO.userError "Run this command from the graph clustering Lean directory."
  return names

/-- Read the most complete part of each compiled module, as in LeanChecker. -/
unsafe def readProofData (name : Name) : IO ModuleData := do
  let path ← findOLean name
  let mut paths := #[path]
  for level in #[OLeanLevel.server, OLeanLevel.private] do
    let file := level.adjustFileName path
    if ← file.pathExists then paths := paths.push file
  let parts ← readModuleDataParts paths
  let some (data, _) := parts.back? | throw <| IO.userError s!"No data for {name}"
  return data

/-- Collect the names used by the kernel type and body. Include constructors
when following an inductive declaration, as in Lean.CollectAxioms. -/
def dependencies (ci : ConstantInfo) : Array Name :=
  let names := ci.type.getUsedConstants
  match ci with
  | .defnInfo v => names ++ v.value.getUsedConstants
  | .thmInfo v => names ++ v.value.getUsedConstants
  | .opaqueInfo v => names ++ v.value.getUsedConstants
  | .inductInfo v => names ++ v.ctors.toArray
  | _ => names

/-- Trace every project theorem through the replayed environment, including
private and generated proofs. No cached list of imported axioms is needed. -/
def checkDependencies (kernel : Kernel.Environment)
    (constants : Std.HashMap Name ConstantInfo) : IO Unit := do
  let mut todo : Array Name := #[]
  for (n, ci) in constants do
    if let .thmInfo _ := ci then todo := todo.push n
  let roots := todo.size
  let mut seen : Std.HashSet Name := {}
  let mut axioms : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some ci := kernel.find? n
      | throw <| IO.userError s!"Missing declaration {n}"
    if let .axiomInfo _ := ci then
      unless [``propext, ``Classical.choice, ``Quot.sound].contains n do
        throw <| IO.userError s!"Unexpected axiom {n}"
      axioms := axioms.insert n
    todo := todo ++ dependencies ci
  IO.println s!"Tracing {roots} theorem constants visited {seen.size} constants."
  IO.println s!"Axioms used: {axioms.toList}"

/-- Export just the project edges for inspecting the proof of a numbered
result. The axiom check independently follows external declarations too. -/
def writeEdges (constants : Std.HashMap Name ConstantInfo) : IO Unit := do
  let path := ".lake/proof-edges.jsonl"
  IO.FS.withFile path .write fun file => do
    for (n, ci) in constants do
      let names := (dependencies ci).filter fun x => constants.contains x
      let proof := match ci with | .thmInfo _ => true | _ => false
      let row := Json.arr #[toJson n.toString, toJson proof, toJson (names.map Name.toString)]
      file.putStrLn row.compress
  IO.println s!"Wrote the project dependencies to {path}."

unsafe def main (args : List String) : IO Unit := do
  unless args.isEmpty || args == ["--dependencies"] do
    throw <| IO.userError "Pass --dependencies to export project dependencies, or run without arguments."
  initSearchPath (← findSysroot)
  let names ← projectNames
  let mut external : NameSet := {}
  let mut decls : Std.HashMap Name ConstantInfo := {}
  let mut modules := 0
  let mut proofs := 0
  let mut helpers := 0
  for mod in names do
    let data ← readProofData mod
    modules := modules + 1
    for imp in data.imports do
      unless names.contains imp.module do
        external := external.insert imp.module
    for ci in data.constants do
      -- Follow Lean's replay rule for executable implementation details.
      -- Never skip a theorem or an axiom.
      if ci.isUnsafe || ci.isPartial then
        let .defnInfo _ := ci | throw <| IO.userError s!"Unsupported declaration {ci.name}"
        helpers := helpers + 1
        continue
      if let .axiomInfo _ := ci then
        throw <| IO.userError s!"Project axiom {ci.name}"
      if ci.getUsedConstantsAsSet.contains ``sorryAx then
        throw <| IO.userError s!"Unfinished declaration {ci.name}"
      if let some prev := decls[ci.name]? then
        unless prev == ci do
          throw <| IO.userError s!"Conflicting declarations for {ci.name}"
      else
        decls := decls.insert ci.name ci
        if let .thmInfo _ := ci then proofs := proofs + 1
  let imports := external.toList.toArray.map fun mod => ({ module := mod } : Import)
  IO.println s!"Read {modules} project modules and {imports.size} direct external imports."
  IO.println s!"Excluded {helpers} unsafe or partial implementation helpers per Lean.Replay."
  let constants := decls
  withImportModules imports {} fun env => do
    for (n, _) in constants do
      if (env.toKernelEnv.find? n).isSome then
        throw <| IO.userError s!"Project declaration already present in dependencies: {n}"
    let kernel ← env.toKernelEnv.replay constants
    checkDependencies kernel constants
  if !args.isEmpty then writeEdges constants
  IO.println s!"Kernel replay passed for {decls.size} declarations including {proofs} theorem constants."
