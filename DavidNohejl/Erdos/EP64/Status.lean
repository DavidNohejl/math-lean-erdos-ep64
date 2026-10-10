module

public import DavidNohejl.Erdos.EP64.Basic       -- IsCubicMinimalCounterExample
public import DavidNohejl.Erdos.EP64.CutVertex   -- NoBalancedBridge
public import DavidNohejl.Erdos.EP64.Gadget      -- TwoAttachmentGadget, PathLenIn
public import DavidNohejl.Erdos.EP64.ExistSeed      -- SmallSeedHypothesis
public import DavidNohejl.Erdos.EP64.GadgetImpossible -- TSideRun
namespace DavidNohejl.Erdos.EP64
open DavidNohejl.Erdos.EP64
open DavidNohejl.Erdos.EP64.Basic

open scoped Classical


/-- All remaining open mathematical reductions for the 2-attachment gadget step. -/
public structure TwoCutReductionHypotheses.{u} : Prop where
  /-- External path search requiring only the verified 2 · 2^j volume -/
  run : TSideRun.{u}
  /-- The chord case u_p ~ u_q is impossible -/
  unbalanced_chord : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    IsCubicMinimalCounterExample G → NoBalancedBridge G →
    ∀ (E : TwoAttachmentGadget G) {up uq : V},
      G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s →
      G.Adj up uq →
      2 * (Nat.card E.s + 2) ≤ Nat.card V + 2 → False
  small_seed : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
    IsCubicMinimalCounterExample G →
    ∀ (E : TwoAttachmentGadget G) (up uq : V) (j : ℕ), SmallSeedHypothesis G E up uq j

theorem full_reduction_status : TwoCutReductionHypotheses := {
  run := by sorry            -- 1. TSideRun
  unbalanced_chord := by sorry       -- 2. External chord elimination
  small_seed  := by sorry -- 3. Unbalanced scale bound
}

end DavidNohejl.Erdos.EP64
