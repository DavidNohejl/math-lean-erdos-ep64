import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic
import DavidNohejl.Erdos.EP64.Gadget
import DavidNohejl.Erdos.EP64.Walks
import DavidNohejl.Erdos.EP64.ChordResolution
import DavidNohejl.Erdos.EP64.InducedDegree
import DavidNohejl.Erdos.EP64.PendantComponent
import DavidNohejl.Erdos.EP64.GadgetImpossible
import DavidNohejl.Erdos.EP64.CutVertex
import DavidNohejl.Erdos.EP64.TwoCut
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Data.Finset.Card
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



def TwoAttachmentGadget.toSubgraph (E : TwoAttachmentGadget G) : G.Subgraph where
  verts := E.s
  Adj u v := G.Adj u v ∧ u ∈ E.s ∧ v ∈ E.s
  adj_sub := fun h => h.1
  edge_vert := fun h => h.2.1
  symm := Std.Symm.mk (fun {_ _} h => ⟨h.1.symm, h.2.2, h.2.1⟩)

-- =====================================================================
-- 2-CUT GADGET CONSTRUCTION AND 3-CONNECTIVITY
-- =====================================================================

/-- Standard vertex 3-connectivity: deleting any set of at most 2 vertices
    leaves the remaining induced subgraph connected. -/
def IsThreeConnected (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ (S : Set V),
    Set.ncard S ≤ 2 → (H.induce (Sᶜ : Set V)).Connected

lemma cubic_card_ge_four [Nonempty V] (h_min : IsCubicMinimalCounterExample G) :
    4 ≤ Fintype.card V := by
  obtain ⟨v⟩ := ‹Nonempty V›
  have h := G.degree_lt_card_verts v
  rw [← SimpleGraph.deg_eq_degree, h_min.deg_eq v] at h
  omega

/-- The minimal counterexample to the Erdős–Gyárfás conjecture is 3-connected. -/
theorem minimal_counterexample_is_three_connected [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G) : IsThreeConnected G := by
  refine ⟨minimal_counterexample_connected G h_min, fun S hS => ?_⟩
  by_cases h_pre : (G.induce (Sᶜ : Set V)).Preconnected
  · have h4 := cubic_card_ge_four G h_min
    have hS' : Fintype.card S ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hS
    have h_compl := Fintype.card_compl_set S
    have : Nonempty ↥(Sᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    exact ⟨h_pre⟩
  · obtain ⟨E, hE⟩ := exists_gadget_of_cut G h_min S hS h_pre
    exact (two_attachment_gadget_impossible G h_min E hE).elim

end DavidNohejl.Erdos.EP64
