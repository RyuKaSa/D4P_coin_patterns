# Verification

## Level 1: Lean kernel

- **Status:** passed, 2026-12-21. `lean proof/Proof.lean`, Lean 4.29.0, core library only, about 50 s.
- **Output:**
```
'part1_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'part3_counterexamples' depends on axioms: [propext, Classical.choice, Quot.sound]
'part1_false' depends on axioms: [propext, Classical.choice, Quot.sound]
'part3_false' depends on axioms: [propext, Classical.choice, Quot.sound]
```
- **Search of the file:** no `sorry`, `admit`, `axiom`, `native_decide`, `implemented_by`, `extern` or `unsafe`.

## Level 2: statement fidelity (Claude, AI review, light check)

- **Status:** passed, 2026-12-21.
- The Lean definitions (`Pay`, `Greedy`, `Orderly`, `Pattern`, lines 17-58) state the greedy method, orderly (greedy is optimal for every amount) and the prefix pattern + + + − … − +. `Part1` and `Part3` state parts 1 and 3 of Conjecture 5.2 of arXiv 2303.00078; `part1_false` and `part3_false` prove their negations for every r ≥ 4.
- This is a light check: the families D and G were compared with the paper by name only.

## Level 3: human review (RyuKaSa)

- **Status:** not yet.
