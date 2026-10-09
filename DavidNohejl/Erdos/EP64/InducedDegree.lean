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


/-- Shows that an attachment port of a 2-cut has induced degree 2
    in $K \cup \{p, q\}$ when the two cut vertices are adjacent -/
public lemma two_cut_adjacent_port_degree_two
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_cubic : ∀ v : V, G.deg v = 3)
    (S : Set V) (p q : V) (hS_eq : S = {p, q})
    (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
    (port_degree_ne_three : ∀ x ∈ S, ∀ (hx : x ∈ K ∪ S),
      (G.induce (K ∪ S)).deg ⟨x, hx⟩ ≠ 3)
    (port_has_neighbor : ∀ x ∈ S, ∃ w ∈ K, G.Adj x w)
    (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S)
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
    have h_ne_3 := port_degree_ne_three x hx_S hx_mem
    obtain ⟨w, hw_K, hxw_adj⟩ := port_has_neighbor x hx_S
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

/-- A walk in `H` starting inside a set `R` that `H`-edges cannot leave stays inside `R`. -/
public lemma reachable_stays {W : Type*} (H : SimpleGraph W) (R : Set W)
    (hR : ∀ a ∈ R, ∀ b, H.Adj a b → b ∈ R) {a b : W}
    (h : H.Reachable a b) (ha : a ∈ R) : b ∈ R := by
  obtain ⟨walk⟩ := h
  revert ha
  induction walk with
  | nil => intro ha; exact ha
  | cons hadj _ ih => intro ha; exact ih (hR _ ha _ hadj)

/-- If `K` is closed under adjacency away from `y`, and `H - y` is preconnected,
    then `K` contains every vertex other than `y` as soon as it contains one. -/
public lemma mem_of_preconnected_compl_singleton {W : Type*} (H : SimpleGraph W) (y : W)
    (h_pre : (H.induce ({y}ᶜ : Set W)).Preconnected)
    (K : Set W) (h_closed : ∀ z ∈ K, ∀ v, v ≠ y → H.Adj z v → v ∈ K)
    {u x : W} (hu : u ∈ K) (hu_ne : u ≠ y) (hx_ne : x ≠ y) : x ∈ K := by
  have h_R : ∀ a ∈ {a : ↥({y}ᶜ : Set W) | (a : W) ∈ K}, ∀ b,
      (H.induce ({y}ᶜ : Set W)).Adj a b →
      b ∈ {a : ↥({y}ᶜ : Set W) | (a : W) ∈ K} :=
    fun a ha b hab => h_closed a.1 ha b.1 b.2 hab
  exact reachable_stays (H.induce ({y}ᶜ : Set W)) _ h_R
    (h_pre ⟨u, hu_ne⟩ ⟨x, hx_ne⟩) hu
