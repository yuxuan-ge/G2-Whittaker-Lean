"""Check the release source inventory, named statements and transitive axioms.
This script does not derive mathematical results: Lean checks the proofs.
"""
from pathlib import Path
import argparse
import collections
import csv
import hashlib
import re
import subprocess

base = Path(__file__).resolve().parent
verification = base / "verification"
parser = argparse.ArgumentParser(description=__doc__)
parser.add_argument("--index", action="store_true",
                    help="write the replayed theorem index for comparison")
args = parser.parse_args()

def stop(msg):
    raise SystemExit(msg)

manifest = {}
for line in (verification / "SOURCE_SHA256SUMS").read_text().splitlines():
    digest, name = line.split()
    if name in manifest:
        stop(f"Duplicate source manifest entry: {name}")
    manifest[name] = digest
sources = sorted((base / "G2").rglob("*.lean"))
all_sources = {str(p.relative_to(base)) for p in sources}
if len(sources) != 77 or set(manifest) != all_sources | {"G2.lean", "Check.lean"}:
    stop("Unexpected module inventory")
for name, digest in manifest.items():
    if hashlib.sha256((base / name).read_bytes()).hexdigest() != digest:
        stop(f"Source hash mismatch: {name}")
print(f"Verified {len(sources)} unchanged computation modules and both entry files.")
imports = set(re.findall(r"^import G2\.(\w+)$",
                         (base / "G2.lean").read_text(), re.M))
if imports != {p.stem for p in sources}:
    stop("G2.lean must directly import every computation module")

rows = []
for src in sources:
    code = src.read_text(encoding="utf8")
    namespaces = re.findall(r"^namespace (\S+)\s*$", code, re.M)
    if len(namespaces) != 1:
        stop(f"Unexpected namespace structure: {src}")
    for line_no, line in enumerate(code.splitlines(), 1):
        m = re.match(r"^(?:theorem|lemma)\s+([^\s:(]+)", line)
        if m:
            rows.append((str(src.relative_to(base)), line_no,
                         namespaces[0] + "." + m[1]))
        elif re.search(r"^(?:(?:@\[.*?\]|private|protected|noncomputable|local)\s+|\s+)*(?:theorem|lemma)\s+", line):
            stop(f"Unexpected declaration format: {src}:{line_no}")
    if re.search(r"\b(sorry|admit|axiom|native_decide|unsafe|implemented_by|sorryAx|extern|ofReduceBool|ofReduceNat|run_tac)\b", code):
        stop(f"Unexpected proof escape hatch: {src}")

if len(rows) != 717 or len({name for _, _, name in rows}) != 717:
    stop("Unexpected named theorem count")
check = "import G2\nset_option format.width 500\n\n" + "".join(
    "#print axioms " + name + "\n" for _, _, name in rows)
if (base / "Check.lean").read_text(encoding="utf8") != check:
    stop("Check.lean does not match the source declarations")
print("$ lake env lean Check.lean", flush=True)
p = subprocess.run(["lake", "env", "lean", "Check.lean"], cwd=base,
                   encoding="utf8", stdout=subprocess.PIPE,
                   stderr=subprocess.STDOUT)
print(p.stdout, end="")
print("Lean exit:", p.returncode, flush=True)
p.check_returncode()

deps = {}
for line in p.stdout.splitlines():
    m = re.fullmatch(r"'([^']+)' (?:does not depend on any axioms|depends on axioms: \[([^\]]*)\])", line.strip())
    if not m:
        stop("Unexpected Lean report: " + line)
    name, raw = m.groups()
    if name in deps:
        stop("Duplicate Lean report: " + name)
    allowed = sorted(x.strip() for x in (raw or "").split(",") if x.strip())
    if set(allowed) - {"propext", "Classical.choice", "Quot.sound"}:
        stop("Unexpected axiom dependencies: " + name)
    deps[name] = ", ".join(allowed) or "none"
if set(deps) != {name for _, _, name in rows}:
    stop("Missing or extra axiom report")

expected_path = verification / "THEOREM_INDEX.tsv"
with expected_path.open(encoding="utf8") as f:
    reader = csv.reader(f, delimiter="\t")
    header = next(reader)
    expected = [(r[0], int(r[1]), r[2], r[3]) for r in reader]
current = [(file, line, name, deps[name]) for file, line, name in rows]
if current != expected:
    stop("The full theorem index differs from the frozen release record")
print("Verified theorem records:", len(current))
for axioms, n in sorted(collections.Counter(deps.values()).items()):
    print(f"{n:4d}  {axioms}")
print("No dependencies outside propext, Classical.choice, Quot.sound.")
if args.index:
    output = verification / "REPLAY_THEOREM_INDEX.tsv"
    with output.open("w", encoding="utf8", newline="") as f:
        writer = csv.writer(f, delimiter="\t", lineterminator="\n")
        writer.writerow(header)
        writer.writerows(current)
    print("Wrote", output.name)
