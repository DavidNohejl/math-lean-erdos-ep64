module
public import DavidNohejl.Erdos.EP64.ThreeConnectivity

namespace DavidNohejl.Erdos.EP64
open DavidNohejl.Erdos.EP64
/-!

- OPEN mathematics: TSideRun hypothesi0s, balanced case, and three cases handled in current version:
   1) u_p = u_q (the shift-2 branch, around line 141). In the flip the T path has length 0, so the crossing cycle has length 2^j + 1, which is never a power of 2.
    This case needs another argument.
   2) A chord G.Adj u_p u_q (the shift-3 branch, around line 213).
   3) p adjacent to q.

After the refactor, most of this file can be archived, except isCycle_append_reverse
After the refactor, whole proof becomes fully resolved, CONDITIONAL ON HYPOTHESIS TSideRun

TSideRun is not as complex as the general Erdős–Gyárfás conjecture
because you are armed with the global minimality and cubic structure of $G$.
 However, mathematically it is the core inductive bridge of the proof:
  it reduces the global non-existence of dyadic cycles to an arithmetic path-length
   density statement in cubic 2-port networks
!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
--/

universe u
variable {V : Type u} [Fintype V]

variable (G : SimpleGraph V)

open scoped Classical


/-- All remaining open mathematical reductions for the 2-attachment gadget step. -/
public structure TwoCutReductionHypotheses : Prop where
  run : TSideRun.{u}
  no_chord : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : TwoAttachmentGadget G) {up uq : V},
    G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s → ¬ G.Adj up uq
  balanced_scale : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : TwoAttachmentGadget G) (j : ℕ),
    2 ≤ j → PathLenIn G E.s E.p E.q (2 ^ j - 1) → 3 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V)


#print axioms minimal_counterexample_is_three_connected
theorem full_reduction_status : TwoCutReductionHypotheses := {
  run := by sorry            -- 1. TSideRun
  no_chord := by sorry       -- 2. External chord elimination
  balanced_scale := by sorry -- 3. Unbalanced scale bound
}

end DavidNohejl.Erdos.EP64
