# Truth gate

Read this before changing any Lean statement or writing any public claim (paper, README, Zenodo) about this repository.

**The vacuity trap.** A paper's claim is English; Lean can check `formal_claim ↔ paper_claim` only once `paper_claim` is itself Lean. If `paper_claim` were defined as `formal_claim` (or unfolded to it), `intended_correspondence` would be `Iff.rfl` and would prove nothing. That is forbidden.

**The lock.**
- `EllipticCurveRankZero/Semantics.lean` holds `formal_claim` (what the descent proves), `paper_claim` (an independent transcription of Theorem 1.1 of the paper, quoted verbatim from `paper/main-theorem.tex` with that file's sha256), and `intended_correspondence : formal_claim ↔ paper_claim`, proved by real reasoning.
- `truth-gate.lock.json` stores the hashes of both statements, the paper statement file and its sha256, the toolchain and the approval record. Changing a locked statement needs the author's explicit approval and a new lock.
- `scripts/verify_lock.py` and `.github/workflows/truth-gate.yml` fail on: a missing lock or correspondence, `paper_claim` mentioning `formal_claim`, a correspondence proved by `rfl`, a changed statement or paper file, a missing verbatim quote, `sorry`/`admit`/`native_decide`, a failed `lake build`, or any axiom beyond `propext`, `Classical.choice`, `Quot.sound` in the locked theorems.

**Scope of the locked claim.** `E : y² = x³ + x² − 12` has `E(ℚ) = {O, (2,0)}` and Mordell–Weil rank 0. Nothing about the Tate–Shafarevich group is defined or claimed. Public text states exactly this claim, with the certified commit, toolchain, `#print axioms` output and the rebuild command `lake exe cache get && lake build`.

The kernel certifies only that a proof inhabits the locked proposition; whether the transcription is faithful to the English sentence is a human judgement (author or independent reviewer).
