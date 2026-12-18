"""Print local Lean sources in dependency order. All imports here are one per line."""
import argparse
import re
from pathlib import Path

ROOT = Path(__file__).resolve().parents[1] / "lean"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("target", nargs="?", default="all",
                    choices=["transfer", "design", "machine", "base", "all"])
target = parser.parse_args().target

sources = {}
for path in sorted(ROOT.rglob("*.lean")):
    if path.stem in sources:
        raise ValueError(f"Ambiguous module {path.stem}")
    sources[path.stem] = path

visiting = set()
done = set()


def visit(name):
    if name in done:
        return
    if name in visiting:
        raise ValueError(f"Cyclic import at {name}")
    visiting.add(name)
    for line in sources[name].read_text().splitlines():
        if line.startswith("import "):
            if not re.fullmatch(r"import [\w.]+", line):
                raise ValueError(f"Check import syntax in {name} at {line!r}")
            dep = line.split()[1]
            if dep in sources:
                visit(dep)
            elif dep != "Init" and not dep.startswith("Mathlib."):
                raise ValueError(f"Unknown import {dep} in {name}")
    visiting.remove(name)
    print(sources[name])
    done.add(name)


if target == "base":
    for mod, file in sources.items():
        if file.parent == ROOT:
            visit(mod)
else:
    entry = {"transfer": "DistanceRank", "design": "ColumnTests",
             "machine": "UMachine", "all": "UMachine"}
    visit(entry[target])
    if target == "all":
        # Check the whole machine before importing any supplementary proof.
        for mod in sources:
            visit(mod)
