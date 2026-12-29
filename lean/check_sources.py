"""Check source coverage and register links without a LaTeX checkout.

This checks the project's conventions for imports and declarations. The Lean
build checks proofs and axiom dependencies. See tools/Replay.lean for the
fresh kernel check including private declarations.
"""

from collections import Counter
from pathlib import Path
import re


HERE = Path(__file__).resolve().parent


def read(file):
    return (HERE / file).read_text(encoding="utf-8-sig")


def require(condition, message):
    if not condition:
        raise SystemExit(message)


def source_index():
    """Read the top-level namespace and declaration form used here."""
    roots = re.findall(r'"(\w+)"', read("lakefile.toml").split("roots =")[1])
    files = {f.stem for f in HERE.glob("*.lean")}
    require(len(roots) == len(files) and set(roots) == files,
            f"Review Lake roots. Differing modules {sorted(files ^ set(roots))}")
    imports, public = {}, {}
    private = 0
    for mod in roots:
        source = read(mod + ".lean")
        forbidden = re.search(
            r"\b(?:sorry|sorryAx|admit|native_decide|implemented_by|skipKernelTC)\b"
            r"|^\s*(?:private |public )?(?:axiom |unsafe def |partial def )", source, re.M)
        require(not forbidden, f"Review proof or implementation in {mod}.lean at {forbidden}")
        imports[mod] = set(re.findall(r"^(?:(?:public |meta )*)import (\S+)", source, re.M))
        ns = ""
        for i, line in enumerate(source.splitlines(), 1):
            if line.startswith("namespace "):
                name = line.split()[1]
                ns = name if name.startswith("GraphClustering") else ns + "." + name
            if line.startswith("end ") and ns.endswith("." + line.split()[1]):
                ns = ns.removesuffix("." + line.split()[1])
            m = re.match(r"^\s*(?:@\[[^\n]*?\]\s+)?(private )?(?:theorem|lemma)\s+([^\s(:{\[]+)", line)
            if not m:
                continue
            if m[1]:
                private += 1
                continue
            require(ns.startswith("GraphClustering"), f"Review namespace at {mod}:{i}")
            name = (ns.removeprefix("GraphClustering") + "." + m[2]).strip(".")
            require(name not in public, f"Duplicate declaration {name}")
            public[name] = (mod, i)
    seen, pending = set(), ["GraphClustering"]
    while pending:
        mod = pending.pop()
        if mod in seen:
            continue
        seen.add(mod)
        for dep in imports[mod]:
            if dep in files:
                pending.append(dep)
            else:
                require(dep.split(".")[0] in {"Mathlib", "Lean", "Std", "Init"},
                        f"Review external import {dep} in {mod}")
    require(seen == files, f"Modules outside the import tree {sorted(files - seen)}")
    print(f"{len(seen)} modules reachable from GraphClustering. Found {len(public)} public "
          f"and {private} private theorem or lemma declarations.")
    return public


def check_audit(public):
    root = read("GraphClustering.lean")
    names = re.findall(r"\x60\x60([^\s,\]]+)", root.split("let allowed")[0])
    require(Counter(names) == Counter(public.keys()),
            f"Review the audit list. Differing names {sorted(set(names) ^ set(public))[:10]}")
    blocks = re.findall(r"^private meta def (auditBlock\d+) ", root, re.M)
    calls = re.findall(r"\bauditBlock\d+\b", root.split("let results :=")[1])
    require(blocks and blocks == calls, "Review the calls to the audit blocks.")
    print(f"All {len(names)} public names occur exactly once in the {len(blocks)} audit blocks.")


def check_register(public):
    rows = [line.split(" | ") for line in read("RESULTS.md").splitlines()
            if re.match(r"^\| \d+ \|", line)]
    require(all(len(row) == 7 for row in rows), "Expected seven columns in RESULTS.md.")
    require(len(rows) == 31 and {int(r[0][2:]) for r in rows} == set(range(1, 32))
            and {int(r[1]) for r in rows} == set(range(1, 32)), "Check the result numbers.")
    require(len({r[3] for r in rows}) == 31, "Check the result labels.")
    locations = {loc: name for name, loc in public.items()}
    roots = {}
    for row in rows:
        prerequisites = [] if row[5] == "—" else row[5].split(", ")
        require(all(x.isdigit() and int(x) in roots for x in prerequisites),
                f"Review the prerequisites for {row[3]} in RESULTS.md.")
        refs = re.findall(r"\[([\w.]+)\]\(([\w]+)\.lean#L(\d+)\)", row[6])
        require(refs and len(refs) == len(re.findall(r"\]\([\w]+\.lean#L\d+\)", row[6])),
                f"Link each declaration for {row[3]} using its Lean name.")
        linked = set()
        for name, mod, line in refs:
            n = locations.get((mod, int(line)))
            require(n and (n == name or n.endswith("." + name)),
                    f"Review {name} at {mod}.lean:{line}")
            linked.add("GraphClustering." + n)
        roots[int(row[0][2:])] = (row[2], int(row[1]), linked)
    print("All 31 register rows link to audited declarations.")
    return roots


if __name__ == "__main__":
    index = source_index()
    check_audit(index)
    check_register(index)
