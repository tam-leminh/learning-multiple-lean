"""Compare the registered results with the local dependencies from Lean's kernel replay.

Run after rebuilding and replaying with --dependencies. The register numbers here
are the numbers used in Lean. See DEPENDENCIES.md for the current numbers.
"""

import argparse
from collections import deque
import json
import sys

from check_sources import HERE, read, require, source_index, check_audit, check_register


def read_edges(public):
    path = HERE / ".lake" / "proof-edges.jsonl"
    require(path.is_file(), "Rebuild, then run lake env lean -j1 --run tools/Replay.lean --dependencies")
    edges, proofs = {}, set()
    with path.open(encoding="utf-8") as f:
        for line in f:
            name, theorem, deps = json.loads(line)
            require(name not in edges, f"Duplicate declaration {name}")
            edges[name] = sorted(set(deps))
            if theorem:
                proofs.add(name)
    missing = set().union(*edges.values()) - edges.keys()
    require(not missing, f"Missing local dependencies {sorted(missing)[:3]}")
    absent = public.keys() - proofs
    require(not absent, f"Missing public proofs {sorted(absent)[:3]}")
    return edges, proofs


def trace(roots, edges):
    """Record one shortest path from any root, including private intermediate steps."""
    todo = deque(sorted(roots))
    parent = dict.fromkeys(todo)
    while todo:
        name = todo.popleft()
        for dep in edges[name]:
            if dep not in parent:
                parent[dep] = name
                todo.append(dep)
    return parent


def table(rows, public, edges, proofs):
    yield "| Lean | Paper | Linked proofs | Public proofs | Theorem constants | Other Lean results reached |"
    yield "|---|---|---:|---:|---:|---|"
    union, starts = set(), set()
    for k, (kind, paper_number, roots) in sorted(rows.items()):
        used = trace(roots, edges).keys()
        others = [str(i) for i, (_, _, names) in sorted(rows.items()) if i != k and names & used]
        yield (f"| {kind} {k} | {paper_number} | {len(roots)} | {len(used & public.keys()):,} | "
               f"{len(used & proofs):,} | {', '.join(others) or '—'} |")
        union.update(used)
        starts.update(roots)
    yield (f"| **Union** | | {len(starts)} | {len(union & public.keys()):,} | "
           f"{len(union & proofs):,} | |")


def display(name, public):
    if name in public:
        mod, line = public[name]
        return f"{name.removeprefix('GraphClustering.')}  ({mod}.lean#L{line})"
    return name


def resolve(suffix, edges):
    if suffix in edges:
        return suffix
    candidates = [n for n in edges if n.endswith("." + suffix)]
    require(len(candidates) == 1, f"Expected one match for {suffix}, found {sorted(candidates)[:8]}")
    return candidates[0]


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--lean", type=int, choices=range(1, 32), metavar="1..31",
                        help="start from the listed proofs of this result by its Lean number")
    group = parser.add_mutually_exclusive_group()
    group.add_argument("--list", action="store_true", help="show all public proofs reached")
    group.add_argument("--to", help="trace to a Lean declaration by name or unique suffix")
    group.add_argument("--table", action="store_true", help="print a fresh Markdown table")
    args = parser.parse_args()
    if (args.to or args.list) and not args.lean:
        parser.error("supply --lean when using --to or --list")
    if args.table and args.lean:
        parser.error("--table covers all results")
    index = source_index()
    check_audit(index)
    rows = check_register(index)
    public = {"GraphClustering." + n: loc for n, loc in index.items()}
    edges, proofs = read_edges(public)
    summary = list(table(rows, public, edges, proofs))
    if args.table:
        print("\n".join(summary))
        return
    require(summary == [line for line in read("DEPENDENCIES.md").splitlines() if line.startswith("|")],
            "Dependency counts changed. Check the build and compare with --table.")
    print(f"Checked all 31 rows against {len(proofs):,} theorem constants in {len(edges):,} declarations.")
    if not args.lean:
        return
    kind, paper_number, roots = rows[args.lean]
    print(f"{kind} {args.lean} in Lean, {kind} {paper_number} in the paper")
    parent = trace(roots, edges)
    if args.to:
        target = resolve(args.to, edges)
        if target not in parent:
            print(f"No dependency path to {target} from these proofs.")
            return
        path = []
        while target is not None:
            path.append(target)
            target = parent[target]
        for i, n in enumerate(reversed(path)):
            print(f"  {i}. {display(n, public)}")
    else:
        for name in sorted((parent.keys() & public.keys()) if args.list else roots):
            print("  " + display(name, public))


if __name__ == "__main__":
    if hasattr(sys.stdout, "reconfigure"):
        sys.stdout.reconfigure(encoding="utf-8")
    main()
