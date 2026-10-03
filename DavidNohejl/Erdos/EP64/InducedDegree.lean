module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ChordResolution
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

/-- If a vertex `v ∈ U` has all its `G`-neighbors contained in `U`,
    its degree in `G.induce U` is equal to its degree in `G`. -/
public lemma induced_deg_of_sealed
    {V : Type*} {G : SimpleGraph V}
    (U : Set V) (v : V) (hv : v ∈ U)
    (h_sealed : ∀ w, G.Adj v w → w ∈ U) :
    (G.induce U).deg ⟨v, hv⟩ = G.deg v := by
  have e_iso : (G.induce U).neighborSet ⟨v, hv⟩ ≃ G.neighborSet v := {
    toFun := fun ⟨⟨w, hwU⟩, hw_adj⟩ => ⟨w, hw_adj⟩
    invFun := fun ⟨w, hw_adj⟩ => ⟨⟨w, h_sealed w hw_adj⟩, hw_adj⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext rfl
  }
  change ((G.induce U).neighborSet ⟨v, hv⟩).ncard = (G.neighborSet v).ncard
  rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
  exact Nat.card_congr e_iso

/-- exactly one exit means induced degree 2 -/
public lemma induced_deg_of_one_exit
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h_cubic : ∀ v, G.deg v = 3) (C : Set V) {x y : V}
    (hx : x ∈ C) (hxy : G.Adj x y) (hy : y ∉ C)
    (h_uniq : ∀ a, G.Adj x a → a ∉ C → a = y) :
    (G.induce C).deg ⟨x, hx⟩ = 2 := by
  classical
  have e_right :
      {a : G.neighborSet x // (a : V) ≠ y} ≃ (G.induce C).neighborSet ⟨x, hx⟩ := {
    toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
      ⟨⟨a, by
        by_contra ha_not_C
        exact ha_ne (h_uniq a ha_adj ha_not_C)⟩, ha_adj⟩
    invFun := fun ⟨⟨a, ha_C⟩, ha_adj⟩ =>
      ⟨⟨a, ha_adj⟩, fun hc => hy (by
        have h' : a = y := hc
        rw [← h']; exact ha_C)⟩
    left_inv := by intro _; ext; rfl
    right_inv := by intro _; ext; rfl
  }
  have e_split := Equiv.sumCompl (fun a : G.neighborSet x => (a : V) = y)
  have h_left : Fintype.card {a : G.neighborSet x // (a : V) = y} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    exact ⟨⟨⟨y, hxy⟩, rfl⟩, fun ⟨⟨a, _⟩, ha_eq⟩ => Subtype.ext (Subtype.ext ha_eq)⟩
  have h3 : Fintype.card (G.neighborSet x) = 3 := by
    rw [Fintype.card_eq_nat_card]; exact h_cubic x
  have h_sum := Fintype.card_congr e_split
  rw [Fintype.card_sum, h_left, Fintype.card_congr e_right, h3] at h_sum
  change Nat.card ((G.induce C).neighborSet ⟨x, hx⟩) = 2
  rw [Nat.card_eq_fintype_card]
  omega


/-- If a vertex `a ∈ C` has degree 2 in `G.induce C`, then `C \ {a, b}` is nonempty
    for any vertex `b`. (Since `a` has 2 distinct neighbors in `C`, at most one can be `b`). -/
public lemma nonempty_interior_of_deg_two {V : Type*} {G : SimpleGraph V} [Fintype V]
    (C : Set V) {a b : V} (ha : a ∈ C)
    (h2 : (G.induce C).deg ⟨a, ha⟩ = 2) :
    (C \ {a, b}).Nonempty := by
  let center : C := ⟨a, ha⟩
  have h_card : ((G.induce C).neighborSet center).ncard = 2 := h2

  obtain ⟨u, hu_adj, w, hw_adj, huw_ne⟩ :
      ∃ u ∈ (G.induce C).neighborSet center, ∃ w ∈ (G.induce C).neighborSet center, u ≠ w := by
    have h_ge : 2 ≤ ((G.induce C).neighborSet center).ncard := by rw [h_card]
    exact Set.one_lt_ncard_iff_nontrivial.mp h_ge
  have hu_ne_center : u ≠ center := (SimpleGraph.ne_of_adj (G.induce C) hu_adj).symm
  have hw_ne_center : w ≠ center := (SimpleGraph.ne_of_adj (G.induce C) hw_adj).symm
  have hu_ne_a : (u : V) ≠ a := fun h => hu_ne_center (Subtype.ext h)
  have hw_ne_a : (w : V) ≠ a := fun h => hw_ne_center (Subtype.ext h)
  have huw_val_ne : (u : V) ≠ (w : V) := fun h => huw_ne (Subtype.ext h)
  by_cases hu_eq_b : (u : V) = b
  · refine ⟨w.1, w.2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hw_ne_a, fun h => huw_val_ne (hu_eq_b.trans h.symm)⟩
  · refine ⟨u.1, u.2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hu_ne_a, hu_eq_b⟩


/-- Shows that an attachment port of a 2-cut has induced degree 2
    in $K \cup \{p, q\}$ when the two cut vertices are adjacent -/
public lemma two_cut_adjacent_port_degree_two
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_cubic : ∀ v : V, G.deg v = 3)
    (S : Set V) (p q : V) (hpq_ne : p ≠ q) (hS_eq : S = {p, q})
    (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
    (port_degree_ne_three : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∀ (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).deg ⟨x, hx⟩ ≠ 3)
    (port_has_neighbor : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∃ w ∈ K, G.Adj x w)
    (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S) (hxy : x ≠ y)
    (hadj_xy : G.Adj x y)
    (hx_mem_union : x ∈ K ∪ ({p, q} : Set V)) :
    (G.induce (K ∪ ({p, q} : Set V))).deg ⟨x, hx_mem_union⟩ = 2 := by
  let s : Set V := K ∪ S
  have hx_mem : x ∈ s := Set.mem_union_right K hx_S
  have hy_mem : y ∈ s := Set.mem_union_right K hy_S

  have hx_deg2_s : (G.induce s).deg ⟨x, hx_mem⟩ = 2 := by
    have h_le_3 : (G.induce s).deg ⟨x, hx_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).deg ⟨x, hx_mem⟩ ≤ G.deg x := by
        rw [SimpleGraph.deg_eq_degree, SimpleGraph.deg_eq_degree]
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        dsimp only at h
        have huv : u = v := congrArg Subtype.val h
        ext
        exact huv
      rw [h_cubic x] at h_le; exact h_le
    have h_ne_3 := port_degree_ne_three x y hx_S hy_S hxy hx_mem
    obtain ⟨w, hw_K, hxw_adj⟩ := port_has_neighbor x y hx_S hy_S hxy
    have hw_s : w ∈ s := Set.mem_union_left S hw_K
    have hadj_xw : (G.induce s).Adj ⟨x, hx_mem⟩ ⟨w, hw_s⟩ := hxw_adj
    have hadj_xy_s : (G.induce s).Adj ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ := hadj_xy
    have hw_ne_y : (⟨w, hw_s⟩ : s) ≠ ⟨y, hy_mem⟩ := by
      intro h
      have hw_eq : w = y := Subtype.ext_iff.mp h
      subst hw_eq
      exact hK_sub hw_K hy_S
    have h_ge_2 : 2 ≤ (G.induce s).deg ⟨x, hx_mem⟩ := by
      rw [SimpleGraph.deg_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      let bad : Finset ((G.induce s).neighborSet ⟨x, hx_mem⟩) :=
        {⟨⟨w, hw_s⟩, hadj_xw⟩, ⟨⟨y, hy_mem⟩, hadj_xy_s⟩}
      have h_card : bad.card = 2 := by
        apply Finset.card_pair
        intro h; exact hw_ne_y (congrArg Subtype.val h)
      have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
      have h_le := Finset.card_le_card h_sub
      rwa [h_card, Finset.card_univ] at h_le
    have h_le_2 : (G.induce s).deg ⟨x, hx_mem⟩ ≤ 2 := by
      cases Nat.lt_or_eq_of_le h_le_3 with
      | inl h_lt => exact Nat.le_of_lt_succ h_lt
      | inr h_eq => exact False.elim (h_ne_3 h_eq)
    exact le_antisymm h_le_2 h_ge_2

  have hs_eq : K ∪ ({p, q} : Set V) = s := by
    dsimp [s]
    rw [← hS_eq]
  have : ({p, q} : Set V) = S := hS_eq.symm
  convert hx_deg2_s
