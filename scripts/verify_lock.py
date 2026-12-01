#!/usr/bin/env python3
# Copyright (c) 2026 Benjamin Stanley Frohman. Licensed under Apache-2.0.
"""Truth gate: static checks of the semantics lock (EllipticCurveRankZero/Semantics.lean) against
truth-gate.lock.json and the paper statement file, then (with --axioms RAWFILE) the #print axioms
output of the locked theorems. Every failure is printed; any failure exits 1."""
import hashlib, json, os, re, sys

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
os.chdir(ROOT)
SEM = "EllipticCurveRankZero/Semantics.lean"
LOCK = "truth-gate.lock.json"
OK_AX = {"propext", "Classical.choice", "Quot.sound"}
fails = []

def sha(path):
    return hashlib.sha256(open(path, "rb").read()).hexdigest()

def block(src, kw, name):
    """Text of `kw name ...` up to the next blank line followed by a top-level item."""
    m = re.search(rf"^{kw} {re.escape(name)}\b.*?(?=^\s*$|\Z)", src, re.M | re.S)
    return m.group(0) if m else None

def norm(t):
    return " ".join(t.split())

if not os.path.isfile(SEM):
    sys.exit(f"TRUTH GATE FAIL: {SEM} missing")
src = open(SEM, encoding="utf-8").read()
lock = json.load(open(LOCK, encoding="utf-8"))

fc = block(src, "def", "formal_claim")
pc = block(src, "def", "paper_claim")
ic = block(src, "theorem", "intended_correspondence")
for nm, b in [("formal_claim", fc), ("paper_claim", pc), ("intended_correspondence", ic)]:
    if b is None:
        fails.append(f"{nm} not found in {SEM}")
if pc is not None and "formal_claim" in pc:
    fails.append("paper_claim refers to formal_claim (alias)")
if ic is not None:
    body = ic.split(":=", 1)[1] if ":=" in ic else ""
    if re.fullmatch(r"\s*(by\s+)?(exact\s+)?(Iff\.rfl|rfl|⟨id, id⟩|Iff\.refl _)\s*", body):
        fails.append("intended_correspondence is proved by rfl / Iff.rfl")
    if len(body.strip()) < 200:
        fails.append("intended_correspondence proof is suspiciously short")
for bad in ["sorry", "admit", "native_decide"]:
    if re.search(rf"\b{bad}\b", src):
        fails.append(f"{SEM} contains {bad}")
if re.search(r"^\s*axiom\s", src, re.M):
    fails.append(f"{SEM} declares an axiom")

paper = lock["paper_statement_file"]
if not os.path.isfile(paper):
    fails.append(f"paper statement file {paper} missing")
else:
    ps = sha(paper)
    if ps != lock["paper_statement_sha256"]:
        fails.append(f"{paper} sha256 {ps} != lock {lock['paper_statement_sha256']}")
    if ps not in src:
        fails.append(f"{SEM} does not record the sha256 {ps} of {paper}")
    tex = open(paper, encoding="utf-8").read()
    m = re.search(r"\\begin\{theorem\}(?:\\label\{[^}]*\})?(.*?)\\end\{theorem\}", tex, re.S)
    if not m:
        fails.append(f"no theorem environment in {paper}")
    else:
        quote = norm(m.group(1))
        qlines = [norm(l.lstrip("> ")) for l in src.splitlines() if l.startswith("> ")]
        if quote not in qlines:
            fails.append(f"verbatim quote of {paper} not found in {SEM} doc comment")
        if quote != norm(lock["paper_statement_text"]):
            fails.append("paper statement text differs from the lock")

for nm, b, key in [("formal_claim", fc, "formal_claim_sha256"), ("paper_claim", pc, "paper_claim_sha256")]:
    if b is not None:
        h = hashlib.sha256(norm(b).encode()).hexdigest()
        if h != lock[key]:
            fails.append(f"{nm} statement hash {h} != lock {lock[key]} (statement changed: needs a new lock)")

if not lock.get("approval"):
    fails.append("lock has no approval record")
if re.search(r"\bSha\b|Shafarevich", lock.get("paper_statement_text", "")):
    fails.append("locked paper statement mentions Sha / Tate-Shafarevich, which is not formalized")

if "--axioms" in sys.argv:
    raw = open(sys.argv[sys.argv.index("--axioms") + 1], encoding="utf-8").read()
    if re.search(r"(^|\s)error", raw):
        fails.append("axiom check file produced errors")
    seen = re.findall(r"'([\w.']+)' depends on axioms: \[([^\]]*)\]", raw)
    names = {n for n, _ in seen}
    for t in lock["locked_theorems"]:
        if t not in names:
            fails.append(f"no #print axioms output for {t}")
    for n, ax in seen:
        extra = {a.strip() for a in ax.split(",") if a.strip()} - OK_AX
        if extra:
            fails.append(f"{n} depends on nonstandard axioms {sorted(extra)}")
    if re.search(r"does not depend on any axioms", raw) is None and not seen:
        fails.append("no axiom output parsed")
    print("\n".join(f"{n}: [{ax}]" for n, ax in seen))

if fails:
    print("TRUTH GATE FAIL:\n" + "\n".join("  " + f for f in fails))
    sys.exit(1)
print(f"TRUTH GATE PASS: lock {LOCK} matches {SEM} and {paper}; approval: {lock['approval']['by']}")
