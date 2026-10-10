**Status.** The main theorem `minimal_counterexample_is_three_connected` has no `sorry`. It takes `hBal` and the bundle `TwoCutReductionHypotheses`. I have not compiled the last round of edits (`ExistSeed.lean`, `Status.lean`, `GadgetImpossible.lean`, `ThreeConnectivity.lean`). Everything below assumes they compile.

## What is proved

- **Reductions:** `no_shared_exit`, `no_adjacent_ports`, `minimal_ce_no_cut_vertex` (given `hBal`), and the minimal-gadget extraction.
- **Seeds:** `exists_seed_S`, and `exists_seed_T` with `k ≠ j`.
- **Chord:** `no_chord` in the nearly-balanced regime, by the complement-gadget argument.
- **Scale:** `|T| ≥ 2·2^j` when the T-seed exponent `k` exceeds `j`.

## What is open

| Item | Where | The issue |
|---|---|---|
| `NoBalancedBridge` (`hBal`) | `CutVertex`, main theorem | A minimal EG counterexample can be a double of a half-size admissible counterexample, which has a bridge. So the 3-connectivity statement is false in that scenario, not just unproved. |
| `run` (`TSideRun`) | `GadgetImpossible` | The core run lemma. The pure version is false without a seed bound, and its precondition (`3·2^j` or `2·2^j`) hides difficulty: with `|T| < 3·2^j` it must derive a contradiction, not find a path. |
| `unbalanced_chord` | `Status` | The chord case with `E` well below half size. The complement gadget is not smaller than `E`, so minimality gives nothing. The seed lengths also don't match what the chord crossing cycle needs. |
| `small_seed` | `Status` | The `k < j` case. A short T-seed gives no size bound, and the claim `|T| ≥ 2·2^j` is the near-Hamiltonian obstruction in another form. |

**Where the real issue is.** The last three items are one difficulty: the shortest dyadic path on one side can be short while the other side is small. That is exactly where "dyadic-free" is hardest to use. I put the odds of proving all of them on this route at about 3 to 5%.

## How to proceed

1. **Check that the statements are not false.** `TSideRun`, `small_seed` and `unbalanced_chord` are named hypotheses, and a false one makes everything built on them vacuous. Pick a small instance of each and try to refute it, or at least confirm that the hypotheses can hold together.
2. **Decide what to do about `hBal`.** It is the only item with a clear fix, the admissible-minimality refactor (all degrees ≥ 3 except possibly one). It is a large refactor, because everything that uses `deg_eq` needs an exceptional vertex. Treat it as a separate project and start by reproving cubicity for the new notion.
3. **Attack `small_seed` and `unbalanced_chord` together.** They share the "short seed on one side" obstruction. A single new idea about the `T` side might settle both, for example a different reduction than suppressing the ports. Try small-`n` experiments (you have the `purerun` and LCF tooling) before more Lean.
4. **Otherwise, park it cleanly.** Keep the bundle as the explicit statement of what the theorem needs. The result stands as a conditional theorem, with the open list written in `Status.lean`.

My recommendation is steps 1 and 3 first, and the refactor only if you commit to the unconditional goal.