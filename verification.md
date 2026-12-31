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

## Second AI review (Claude Opus 5.6, 2026-12-31): passed

RyuKaSa left this review to Claude. It is an AI review in a new session. It is not a human review.

- **Lean:** the file compiles again, with the same axioms and the two example systems as output.
- **Statement:** `Orderly`, `Pattern`, `Part1` and `Part3` were read next to Definition 1.1 and Conjecture 5.2 of arXiv 2303.00078. The families D and G were compared formula by formula with Theorem 4.3 and Definition 5.1 (the light check compared only the names). They match.
- **Small difference, no effect:** the paper defines G for r ≥ 2, and the Lean `Part3` also permits G for r = 1. This makes `Part3` weaker, and the counterexamples have r ≥ 4.
- **Independent test** (Python, from the definitions; the script is not in the repo): the examples with 13 and 14 coins have the pattern + + + − … − +. The 14-coin example is not G, and not D for any a from 2 to 59 (its first gaps give a = 2, and D with a = 2 is different). The Lean versions of D (a = 2, r = 1 to 4) and G (r = 2 to 5) have the pattern, as the paper says.

## Level 3: human review (RyuKaSa)

- **Status:** not done. RyuKaSa left this review to Claude (see "Second AI review" above).
