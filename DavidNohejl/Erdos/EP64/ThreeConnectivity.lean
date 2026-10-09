module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ChordResolution
public import DavidNohejl.Erdos.EP64.InducedDegree
public import DavidNohejl.Erdos.EP64.PendantComponent
public import DavidNohejl.Erdos.EP64.GadgetImpossible
public import DavidNohejl.Erdos.EP64.CutVertex
public import DavidNohejl.Erdos.EP64.TwoCut
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

universe u
variable {V : Type u} [Fintype V]

variable (G : SimpleGraph V)

open scoped Classical


-- =====================================================================
-- MASTER GADGET AVOIDANCE AND IMPOSSIBILITY
-- =====================================================================

-- =====================================================================
-- 2-CUT GADGET CONSTRUCTION AND 3-CONNECTIVITY
-- =====================================================================

/-- Standard vertex 3-connectivity: deleting any set of at most 2 vertices
    leaves the remaining induced subgraph connected. -/
public def IsThreeConnected (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ (S : Set V),
    Set.ncard S ≤ 2 → (H.induce (Sᶜ : Set V)).Connected

/-- A lemma stating that a cubic graph has at least 4 vertices. -/
public lemma cubic_card_ge_four [Nonempty V] (h_min : IsCubicMinimalCounterExample G) :
    4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := G.degree_lt_card_verts v
  rw [← SimpleGraph.deg_eq_degree, h_min.deg_eq v] at h
  omega

/-- All remaining open mathematical reductions for the 2-attachment gadget step. -/
public structure TwoCutReductionHypotheses : Prop where
  run : TSideRun.{u}
  no_chord : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : TwoAttachmentGadget G) {up uq : V},
    G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s → ¬ G.Adj up uq
  balanced_scale : ∀ {V : Type u} [Fintype V] (G : SimpleGraph V) (E : TwoAttachmentGadget G) (j : ℕ),
    2 ≤ j → PathLenIn G E.s E.p E.q (2 ^ j - 1) → 3 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V)

/-- The minimal counterexample to the Erdős–Gyárfás conjecture is 3-connected. -/
public theorem minimal_counterexample_is_three_connected
    [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G)
    (tRun : TSideRun.{u})
    (h_nadj_all : ∀ (E' : TwoAttachmentGadget G) {up uq : V},
      G.Adj E'.p up → G.Adj E'.q uq → up ∉ E'.s → uq ∉ E'.s → ¬ G.Adj up uq)
    (h_balanced_excluded : ∀ (E' : TwoAttachmentGadget G) (j : ℕ),
      2 ≤ j → PathLenIn G E'.s E'.p E'.q (2 ^ j - 1) → 3 * 2 ^ j ≤ Nat.card (E'.sᶜ : Set V))
     : IsThreeConnected G := by
  refine ⟨minimal_counterexample_connected G h_min, fun S hS => ?_⟩
  by_cases h_pre : (G.induce (Sᶜ : Set V)).Preconnected
  · have h4 := cubic_card_ge_four G h_min
    have hS' : Fintype.card S ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hS
    have h_compl := Fintype.card_compl_set S
    have : Nonempty ↥(Sᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    exact ⟨h_pre⟩
  · obtain ⟨E, hE⟩ := exists_gadget_of_cut hBal h_min S hS h_pre
    exact (two_attachment_gadget_impossible tRun h_min hBal E h_nadj_all h_balanced_excluded).elim

public theorem minimal_ce_three_connected_or_balanced_bridge
    [Nonempty V]
    (tRun : TSideRun.{u})
    (h_min : IsCubicMinimalCounterExample G)
    (h_nadj_all : ∀ (E' : TwoAttachmentGadget G) {up uq : V},
      G.Adj E'.p up → G.Adj E'.q uq → up ∉ E'.s → uq ∉ E'.s → ¬ G.Adj up uq)
    (h_balanced_excluded : ∀ (E' : TwoAttachmentGadget G) (j : ℕ),
      2 ≤ j → PathLenIn G E'.s E'.p E'.q (2 ^ j - 1) → 3 * 2 ^ j ≤ Nat.card (E'.sᶜ : Set V)) :
    IsThreeConnected G ∨ ¬ NoBalancedBridge G := by
  by_cases hBal : NoBalancedBridge G
  · exact Or.inl (minimal_counterexample_is_three_connected G h_min hBal tRun h_nadj_all h_balanced_excluded)
  · exact Or.inr hBal

end DavidNohejl.Erdos.EP64
