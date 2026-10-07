/-
  exists_seed_S : staged proof (UNCOMPILED), written against your Basic.lean / Gadget.lean.
  Facts used:
    deg v = (neighborSet v).ncard ;  MinDegreeThree G = ∀ v, G.deg v ≥ 3
    IsPowerOfTwo n = ∃ k, n = 2^k   (so j ≥ 2 must be derived from length ≥ 3)
    cycle_lengths_induce_subset G s : CycleLengths (G.induce s) ⊆ CycleLengths G
       -- NOTE: this lemma (and induceEmbedding) is not marked `public` in Basic.lean;
       -- in a `module` file it must be `public` to be used from another file.
  Block status:  1 ✔ (proof)   2 ✔ (proof)   3 ✔ (proof)   4 sorry + plan   5 ✔ (assembly)
-/
module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open SimpleGraph
open scoped Classical

universe u

/-- `ℓ` is the length of a path from `a` to `b` in `G` all of whose vertices lie in `s`.
(Also defined in GadgetImpossibleFlip.lean; keep only one copy.) -/
def PathLenIn {V : Type*} (G : SimpleGraph V) (s : Set V) (a b : V) (ℓ : ℕ) : Prop :=
  ∃ w : G.Walk a b, w.IsPath ∧ (∀ x ∈ w.support, x ∈ s) ∧ w.length = ℓ

/-! ### Generic edge-adding lemmas -/

section Generic
variable {α : Type*} (K : SimpleGraph α)

lemma neighborSet_sup_edge_left (x y : α) (hxy : x ≠ y) :
    (K ⊔ SimpleGraph.edge x y).neighborSet x = insert y (K.neighborSet x) := by
  ext w
  simp only [Set.mem_insert_iff, SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj,
    SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨-, rfl⟩ | ⟨rfl, -⟩, -⟩)
    · exact Or.inr h
    · exact Or.inl rfl
    · exact absurd rfl hxy
  · rintro (rfl | h)
    · right
      exact ⟨Or.inl ⟨trivial, rfl⟩, hxy⟩
    · left
      exact h

lemma neighborSet_sup_edge_of_ne (x y v : α) (hvx : v ≠ x) (hvy : v ≠ y) :
    (K ⊔ SimpleGraph.edge x y).neighborSet v = K.neighborSet v := by
  ext w
  simp only [SimpleGraph.mem_neighborSet, SimpleGraph.sup_adj, SimpleGraph.edge_adj]
  constructor
  · rintro (h | ⟨⟨rfl, -⟩ | ⟨rfl, -⟩, -⟩)
    · exact h
    · exact absurd rfl hvx
    · exact absurd rfl hvy
  · exact Or.inl

end Generic

/-! ### The closure of the gadget side -/

section Closure
variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- The closure of the gadget side: `G[S]` plus the edge `pq`. -/
def TwoAttachmentGadget.closureS (E : TwoAttachmentGadget G) : SimpleGraph ↥E.s :=
  (G.induce E.s) ⊔ SimpleGraph.edge ⟨E.p, E.hp_mem⟩ ⟨E.q, E.hq_mem⟩

omit [Fintype V] in
lemma TwoAttachmentGadget.ab_ne (E : TwoAttachmentGadget G) :
    (⟨E.p, E.hp_mem⟩ : ↥E.s) ≠ ⟨E.q, E.hq_mem⟩ :=
  fun h => E.h_ne (congrArg Subtype.val h)

/-- BLOCK 1 (size). -/
lemma TwoAttachmentGadget.closureS_card_lt (E : TwoAttachmentGadget G) :
    Fintype.card ↥E.s < Fintype.card V := by
  obtain ⟨x, hx⟩ : ∃ x, x ∉ E.s := by
    by_contra h
    push Not at h
    exact E.h_proper (Set.eq_univ_of_forall h)
  exact Fintype.card_subtype_lt (p := fun y => y ∈ E.s) (x := x) hx

/-- BLOCK 2 (minimum degree). -/
lemma TwoAttachmentGadget.closureS_minDeg (E : TwoAttachmentGadget G)
    (h_pq : ¬ G.Adj E.p E.q) : MinDegreeThree E.closureS := by
  intro v
  by_cases hp : (v : V) = E.p
  · have hv : v = ⟨E.p, E.hp_mem⟩ := Subtype.ext hp
    subst hv
    have hnb : E.closureS.neighborSet ⟨E.p, E.hp_mem⟩ =
        insert ⟨E.q, E.hq_mem⟩ ((G.induce E.s).neighborSet ⟨E.p, E.hp_mem⟩) :=
      neighborSet_sup_edge_left (G.induce E.s) _ _ E.ab_ne
    have hnot : (⟨E.q, E.hq_mem⟩ : ↥E.s) ∉ (G.induce E.s).neighborSet ⟨E.p, E.hp_mem⟩ := by
      intro h
      exact h_pq h
    show 3 ≤ (E.closureS.neighborSet ⟨E.p, E.hp_mem⟩).ncard
    rw [hnb, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have h2 : ((G.induce E.s).neighborSet ⟨E.p, E.hp_mem⟩).ncard = 2 := E.h_deg_p
    omega
  by_cases hq : (v : V) = E.q
  · have hv : v = ⟨E.q, E.hq_mem⟩ := Subtype.ext hq
    subst hv
    have hnb : E.closureS.neighborSet ⟨E.q, E.hq_mem⟩ =
        insert ⟨E.p, E.hp_mem⟩ ((G.induce E.s).neighborSet ⟨E.q, E.hq_mem⟩) := by
      have : E.closureS = (G.induce E.s) ⊔ SimpleGraph.edge ⟨E.q, E.hq_mem⟩ ⟨E.p, E.hp_mem⟩ := by
        unfold TwoAttachmentGadget.closureS
        rw [SimpleGraph.edge_comm]
      rw [this]
      exact neighborSet_sup_edge_left (G.induce E.s) _ _ E.ab_ne.symm
    have hnot : (⟨E.p, E.hp_mem⟩ : ↥E.s) ∉ (G.induce E.s).neighborSet ⟨E.q, E.hq_mem⟩ := by
      intro h
      exact h_pq h.symm
    show 3 ≤ (E.closureS.neighborSet ⟨E.q, E.hq_mem⟩).ncard
    rw [hnb, Set.ncard_insert_of_notMem hnot (Set.toFinite _)]
    have h2 : ((G.induce E.s).neighborSet ⟨E.q, E.hq_mem⟩).ncard = 2 := E.h_deg_q
    omega
  · have hnb : E.closureS.neighborSet v = (G.induce E.s).neighborSet v :=
      neighborSet_sup_edge_of_ne (G.induce E.s) _ _ v
        (fun h => hp (congrArg Subtype.val h)) (fun h => hq (congrArg Subtype.val h))
    show 3 ≤ (E.closureS.neighborSet v).ncard
    rw [hnb]
    have h3 : ((G.induce E.s).neighborSet v).ncard = 3 := E.h_deg_rest v hp hq
    omega

omit [Fintype V] in
/-- An edge of the closure other than `pq` is an edge of `G.induce E.s`. -/
lemma TwoAttachmentGadget.closureS_edge_mem (E : TwoAttachmentGadget G)
    {e : Sym2 ↥E.s} (he : e ∈ E.closureS.edgeSet)
    (hne : e ≠ s(⟨E.p, E.hp_mem⟩, ⟨E.q, E.hq_mem⟩)) :
    e ∈ (G.induce E.s).edgeSet := by
  change e ∈ ((G.induce E.s) ⊔ SimpleGraph.edge ⟨E.p, E.hp_mem⟩ ⟨E.q, E.hq_mem⟩).edgeSet at he
  rw [SimpleGraph.edgeSet_sup, Set.mem_union] at he
  rcases he with h_induce | h_edge
  · exact h_induce
  · exfalso
    apply hne
    rw [SimpleGraph.edgeSet_edge] at h_edge
    exact Set.mem_singleton_iff.mp h_edge.1

omit [Fintype V] in
/-- BLOCK 3 (a cycle of the closure avoiding the new edge is a cycle of `G`). -/
lemma TwoAttachmentGadget.closureS_lift_cycle (E : TwoAttachmentGadget G)
    {v : ↥E.s} (C : E.closureS.Walk v v) (hC : C.IsCycle)
    (hno : s(⟨E.p, E.hp_mem⟩, ⟨E.q, E.hq_mem⟩) ∉ C.edges) :
    C.length ∈ CycleLengths G := by
  have hsub : ∀ e ∈ C.edges, e ∈ (G.induce E.s).edgeSet := fun e he =>
    E.closureS_edge_mem (C.edges_subset_edgeSet he) (fun h => hno (h ▸ he))
  have hcyc : (C.transfer (G.induce E.s) hsub).IsCycle := hC.transfer hsub
  have hmem : (C.transfer (G.induce E.s) hsub).length ∈ CycleLengths (G.induce E.s) :=
    ⟨v, _, hcyc, rfl⟩
  rw [SimpleGraph.Walk.length_transfer] at hmem
  exact cycle_lengths_induce_subset G E.s hmem

omit [Fintype V] in
/-- BLOCK 4 (a cycle through the new edge gives a `p`–`q` path of length `L - 1` inside `S`). -/
lemma TwoAttachmentGadget.closureS_cycle_to_path (E : TwoAttachmentGadget G)
    {v : ↥E.s} (C : E.closureS.Walk v v) (hC : C.IsCycle)
    (hyes : s(⟨E.p, E.hp_mem⟩, ⟨E.q, E.hq_mem⟩) ∈ C.edges) :
    PathLenIn G E.s E.p E.q (C.length - 1) := by
  sorry
  /- PLAN.  a := ⟨p,_⟩, b := ⟨q,_⟩.
     1. `a ∈ C.support` (fst_mem_support_of_mem_edges); `C' := C.rotate`; it is a cycle
        (`IsCycle.rotate`), has the same length and the same edge set up to permutation
        (`Walk.rotate_edges : (c.rotate h).edges ~r c.edges`).
     2. `cases C'`: `cons h P` with `P : Walk x a`, `P.IsPath`, `s(a,x) ∉ P.edges`
        (`Walk.cons_isCycle_iff`).
     3. Case x = b : `P : Walk b a`, a path avoiding the edge ab.
        Case x ≠ b : then `s(a,b) ∈ P.edges`; write `P.reverse = cons h' Q` (path from a);
        `a ∉ Q.support` forces `y = b`, so `Q : Walk b x` and `Q.concat h.symm : Walk b a`
        is a path of length `C.length - 1` avoiding ab.
     4. All its edges are non-ab, so by `closureS_edge_mem` it transfers to `G.induce E.s`;
        reverse it and push along `Walk.map (induceEmbedding G E.s).toHom`
        to get a `G.Walk p q` with support in `E.s`. -/

/-- BLOCK 5 (assembly). -/
lemma TwoAttachmentGadget.exists_seed_S
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G) (h_pq : ¬ G.Adj E.p E.q) :
    ∃ j, 2 ≤ j ∧ PathLenIn G E.s E.p E.q (2 ^ j - 1) := by
  have h_not : ¬ AvoidsDyadic (CycleLengths E.closureS) :=
    h_min.1.2.2 ↥E.s E.closureS E.closureS_card_lt (E.closureS_minDeg h_pq)
  unfold AvoidsDyadic at h_not
  push Not at h_not
  obtain ⟨L, ⟨v, C, hC, rfl⟩, ⟨j, hj⟩⟩ := h_not
  have h3 : 3 ≤ C.length := hC.three_le_length
  have hj2 : 2 ≤ j := by
    by_contra hlt
    push Not at hlt
    interval_cases j <;> omega
  by_cases hyes : s((⟨E.p, E.hp_mem⟩ : ↥E.s), ⟨E.q, E.hq_mem⟩) ∈ C.edges
  · refine ⟨j, hj2, ?_⟩
    have := E.closureS_cycle_to_path C hC hyes
    rwa [hj] at this
  · exact absurd ⟨j, hj⟩ (h_min.1.2.1 _ (E.closureS_lift_cycle C hC hyes))

end Closure

end DavidNohejl.Erdos.EP64
