/-
  exists_seed_S
  Facts used:
    deg v = (neighborSet v).ncard ;  MinDegreeThree G = ∀ v, G.deg v ≥ 3
    IsPowerOfTwo n = ∃ k, n = 2^k   (so j ≥ 2 must be derived from length ≥ 3)
    cycle_lengths_induce_subset G s : CycleLengths (G.induce s) ⊆ CycleLengths G
  Block status:  1 ✔ (proof)   2 ✔ (proof)   3 ✔ (proof)   4 ✔ (proof)    5 ✔ (assembly)
-/
module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open SimpleGraph
open scoped Classical

universe u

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
  let a : ↥E.s := ⟨E.p, E.hp_mem⟩
  let b : ↥E.s := ⟨E.q, E.hq_mem⟩
  have ha : a ∈ C.support :=
    SimpleGraph.Walk.fst_mem_support_of_mem_edges C hyes
  have hC' : (C.rotate a ha).IsCycle := hC.rotate ha
  have hrot : (C.rotate a ha).edges.IsRotated C.edges := C.rotate_edges a ha
  have hyes' : s(a, b) ∈ (C.rotate a ha).edges :=
    hrot.perm.mem_iff.mpr hyes
  have hlen : (C.rotate a ha).length = C.length := by
    simp
  obtain ⟨W, hW, hWlen, hWnot⟩ := cycle_edge_path (C.rotate a ha) hC' hyes'
  have hsub : ∀ e ∈ W.edges, e ∈ (G.induce E.s).edgeSet := fun e he =>
    E.closureS_edge_mem (W.edges_subset_edgeSet he) (fun h => hWnot (h ▸ he))
  let W' := W.transfer (G.induce E.s) hsub
  have hW' : W'.IsPath := hW.transfer hsub

  -- The walk mapped to G:
  --let W_map := W'.map (induceEmbedding G E.s).toHom
  -- Re-anchor endpoints to E.p and E.q:
  --have ha_eq : (induceEmbedding G E.s a : V) = E.p := rfl
  --have hb_eq : (induceEmbedding G E.s b : V) = E.q := rfl
  --have W_G : G.Walk E.p E.q := by
--    cases ha_eq; cases hb_eq; exact W_map

  let W' := W.transfer (G.induce E.s) hsub
  have hW' : W'.IsPath := hW.transfer hsub

  let φ : (G.induce E.s) →g G := {
    toFun := Subtype.val
    map_rel' := fun hadj => hadj
  }
  let W_G : G.Walk E.p E.q := W'.map φ

  refine ⟨W_G, ?_, ?_, ?_⟩
  · exact SimpleGraph.Walk.IsPath.map Subtype.val_injective hW'
  · intro x hx
    dsimp [W_G] at hx
    rw [SimpleGraph.Walk.support_map] at hx
    obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
    exact y.2
  · dsimp [W_G]
    rw [SimpleGraph.Walk.length_map]
    simp only [W', SimpleGraph.Walk.length_transfer]
    omega

/-- BLOCK 5 (assembly). -/
public lemma TwoAttachmentGadget.exists_seed_S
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

lemma PathLenIn.le_card {V : Type*} [Fintype V] {G : SimpleGraph V} {s : Set V}
    {u v : V} {l : ℕ} (hp : PathLenIn G s u v l) :
    l + 1 ≤ Fintype.card s := by
  obtain ⟨w, hw_path, hw_supp, hw_len⟩ := hp
  have h_sub : w.support.toFinset ⊆ s.toFinset := by
    intro x hx
    rw [List.mem_toFinset] at hx
    exact Set.mem_toFinset.mpr (hw_supp x hx)
  have h_card := Finset.card_le_card h_sub
  rw [List.toFinset_card_of_nodup hw_path.support_nodup] at h_card
  rw [SimpleGraph.Walk.length_support, hw_len, Set.toFinset_card] at h_card
  exact h_card

omit [Fintype V] in
/-- From a T-path of length 2^k - 1, we deduce 2^k ≤ |T|. -/
lemma TwoAttachmentGadget.T_scale_of_seed [Fintype V]
    (E : TwoAttachmentGadget G) {u_p u_q : V} {k : ℕ}
    (hp : PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1)) :
    2 ^ k ≤ Fintype.card (↥(E.sᶜ)) := by
  have hk_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  have h_add : (2 ^ k - 1) + 1 = 2 ^ k := Nat.sub_add_cancel hk_pos
  have h_le := PathLenIn.le_card hp
  rw [h_add] at h_le
  convert h_le

lemma scale_of_seed_gt {j k : ℕ} (hjk : j < k) {n : ℕ} (hn : 2 ^ k ≤ n) :
    2 * 2 ^ j ≤ n := by
  have h_pow : 2 ^ (j + 1) ≤ 2 ^ k := Nat.pow_le_pow_right (by omega : 1 ≤ 2) hjk
  have h_eq : 2 ^ (j + 1) = 2 * 2 ^ j := by ring
  omega

omit [Fintype V] in
/-- When the seed satisfies k > j, T has size at least 2 · 2^j. -/
lemma TwoAttachmentGadget.T_scale_of_seed_gt [Fintype V]
    (E : TwoAttachmentGadget G) {u_p u_q : V} {j k : ℕ}
    (h_gt : j < k)
    (hp : PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1)) :
    2 * 2 ^ j ≤ Fintype.card (↥(E.sᶜ)) := by
  have h_seed := TwoAttachmentGadget.T_scale_of_seed E hp
  exact scale_of_seed_gt h_gt h_seed

omit [Fintype V] in
/-- Dichotomy from the seed: either |T| scales by at least 2 · 2^j,
    or T contains a seed path strictly shorter than 2^j - 1. -/
theorem TwoAttachmentGadget.seed_scale_dichotomy [Fintype V]
    (E : TwoAttachmentGadget G) {u_p u_q : V} (j : ℕ)
    (h_seed : ∃ k, 2 ≤ k ∧ k ≠ j ∧ PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1)) :
    (2 * 2 ^ j ≤ Fintype.card (↥(E.sᶜ))) ∨
    (∃ k, 2 ≤ k ∧ k < j ∧ PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1)) := by
  obtain ⟨k, hk_ge, hk_ne, hp⟩ := h_seed
  rcases lt_or_gt_of_ne hk_ne with hk_lt | hk_gt
  · right
    exact ⟨k, hk_ge, hk_lt, hp⟩
  · left
    exact TwoAttachmentGadget.T_scale_of_seed_gt E hk_gt hp

/-- Open hypothesis for the sub-j seed branch. -/
def SmallSeedHypothesis
  (G : SimpleGraph V)
  (E : TwoAttachmentGadget G) (u_p u_q : V) (j : ℕ) : Prop :=
  ∀ (k : ℕ), 2 ≤ k → k < j →
    PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1) →
    2 * 2 ^ j ≤ Fintype.card (↥(E.sᶜ))

/-- Every two-attachment gadget in a cubic minimal counterexample has unique
    external neighbors at ports `p` and `q`. -/
public lemma TwoAttachmentGadget.exists_external_neighbors
    (E : TwoAttachmentGadget G) (h_min : IsCubicMinimalCounterExample G) :
    ∃ (u_p u_q : V),
      G.Adj E.p u_p ∧ G.Adj E.q u_q ∧
      u_p ∉ E.s ∧ u_q ∉ E.s ∧
      (∀ w, G.Adj E.p w → w ∉ E.s → w = u_p) ∧
      (∀ w, G.Adj E.q w → w ∉ E.s → w = u_q) := by
  obtain ⟨u_p, hp_adj, hup, hp_uniq⟩ :=
    E.exists_unique_ext_neighbor_p G (E.extP_eq_one G h_min)
  obtain ⟨u_q, hq_adj, huq, hq_uniq⟩ :=
    E.exists_unique_ext_neighbor_q G (E.extQ_eq_one G h_min)
  exact ⟨u_p, u_q, hp_adj, hq_adj, hup, huq, hp_uniq, hq_uniq⟩


lemma balanced_scale_of_small_seed
    (G : SimpleGraph V) (h_min : IsCubicMinimalCounterExample G)
    (h_ext_ne : ∀ {E : TwoAttachmentGadget G} {up uq : V},
      G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s → up ≠ uq)
    (h_no_chord : ∀ {E : TwoAttachmentGadget G} {up uq : V},
      G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s → ¬ G.Adj up uq)
    (h_small : ∀ (E : TwoAttachmentGadget G) (up uq : V) (j : ℕ),
      SmallSeedHypothesis G E up uq j)
    (E : TwoAttachmentGadget G) (j : ℕ)
    (hj : 2 ≤ j)
    (hp_in : PathLenIn G E.s E.p E.q (2 ^ j - 1))
    (_h_min_len : ∀ i, 2 ≤ i → i < j → ¬ PathLenIn G E.s E.p E.q (2 ^ i - 1)) :
    2 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V) := by
  -- 1. Extract the unique external neighbors u_p and u_q
  obtain ⟨up, uq, hp_adj, hq_adj, hup, huq, hp_uniq, hq_uniq⟩ :=
    E.exists_external_neighbors h_min
  have h_ne := h_ext_ne hp_adj hq_adj hup huq
  have h_nc := h_no_chord hp_adj hq_adj hup huq

  -- 2. Obtain seed path from the complement graph
  obtain ⟨k, hk_ge, hk_ne, hp_out, _h_not_pow⟩ :=
    TwoAttachmentGadget.exists_seed_T h_min E hp_adj hq_adj hup huq hp_uniq hq_uniq
      h_ne h_nc j hj hp_in

  -- 3. Split on k > j vs k < j
  rw [Nat.card_eq_fintype_card]
  rcases TwoAttachmentGadget.seed_scale_dichotomy E j ⟨k, hk_ge, hk_ne, hp_out⟩ with
    h_large | ⟨k', hk'_ge, hk'_lt, hp_out'⟩
  · -- Proved unconditionally (k > j)
    exact h_large
  · -- Discharged by the small seed hypothesis (k < j)
    exact h_small E up uq j k' hk'_ge hk'_lt hp_out'

end Closure



end DavidNohejl.Erdos.EP64
