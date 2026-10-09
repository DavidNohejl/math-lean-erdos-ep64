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

public lemma minimal_counterexample_connected [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G) :
    G.Connected := by
  refine ⟨?_⟩
  intro u v
  by_contra h_not_reach
  let s : Set V := {w : V | G.Reachable u w}
  have hu_in_s : u ∈ s := SimpleGraph.Reachable.refl u
  have hv_notin_s : v ∉ s := fun hv => h_not_reach hv
  have h_proper : s ≠ Set.univ := fun h_univ =>
    hv_notin_s (h_univ ▸ Set.mem_univ v)

  obtain ⟨⟨x, hx⟩, hx_deg⟩ :=
    minimal_ce_proper_induced_low_degree G h_min s h_proper

  have h_all_in_s : ∀ w : V, G.Adj x w → w ∈ s := fun w hw =>
    hx.trans hw.reachable

  have h_deg_eq : (G.induce s).deg ⟨x, hx⟩ = G.deg x :=
    induced_deg_of_sealed s x hx h_all_in_s

  have hx_deg_G : G.deg x ≤ 2 := by
    rw [← h_deg_eq]
    exact hx_deg

  have h3 := h_min.deg_eq x

  omega

lemma two_cut_partition_card_sum
    {V : Type*} [Fintype V]
    (S : Set V) [Fintype S] (hS : Fintype.card S = 2)
    (C : Set V) [Fintype C] (hC : C ⊆ Sᶜ)
    [Fintype ↥((Sᶜ \ C) ∪ S)] [Fintype ↥(C ∪ S)] :
    Fintype.card ↥(C ∪ S) + Fintype.card ↥((Sᶜ \ C) ∪ S) = Fintype.card V + 2 := by
  classical
  -- 1. Disjointness lemmas directly in Finset
  have h_disj_CS : Disjoint C.toFinset S.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_toFinset] at hx1 hx2
    exact (hC hx1) hx2

  have h_disj_DS : Disjoint (Sᶜ \ C : Set V).toFinset S.toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_toFinset] at hx1 hx2
    exact hx1.1 hx2

  have h_disj_CD : Disjoint C.toFinset (Sᶜ \ C : Set V).toFinset := by
    rw [Finset.disjoint_left]
    intro x hx1 hx2
    rw [Set.mem_toFinset] at hx1 hx2
    exact hx2.2 hx1

  -- 2. Expand subtype cards to Finset cards
  rw [← Set.toFinset_card, ← Set.toFinset_card]
  rw [Set.toFinset_union, Set.toFinset_union]
  rw [Finset.card_union_of_disjoint h_disj_CS,
      Finset.card_union_of_disjoint h_disj_DS]
  rw [Set.toFinset_card, Set.toFinset_card, Set.toFinset_card, hS]

  -- 3. C ∪ (Sᶜ \ C) = Sᶜ
  have h_sum_compl : Fintype.card ↥C + Fintype.card ↥(Sᶜ \ C : Set V) = Fintype.card ↥(Sᶜ : Set V) := by
    rw [← Set.toFinset_card, ← Set.toFinset_card, ← Set.toFinset_card]
    have h_union : C.toFinset ∪ (Sᶜ \ C : Set V).toFinset = (Sᶜ : Set V).toFinset := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Set.mem_sdiff]
      constructor
      · rintro (hx | ⟨hx1, _⟩)
        · exact hC hx
        · exact hx1
      · intro hx
        by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · exact Or.inr ⟨hx, hxC⟩
    rw [← h_union, Finset.card_union_of_disjoint h_disj_CD]

  -- 4. Total partition: |Sᶜ| + |S| = |V|
  have h_part : Fintype.card ↥(Sᶜ : Set V) + Fintype.card S = Fintype.card V := by
    have he := Equiv.sumCompl (fun x : V => x ∈ S)
    have hc := Fintype.card_congr he
    rw [Fintype.card_sum, add_comm] at hc
    exact hc

  omega


/-- Bundles an induced subgraph side `C ∪ {p, q}` into a `TwoAttachmentGadget` -/
def make_two_attachment_gadget
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (C : Set V) (p q : V) (hpq : p ≠ q)
    (hp_not_C : p ∉ C) (hq_not_C : q ∉ C)
    (h_sealed : ∀ w ∈ C, ∀ z, G.Adj w z → z ∉ C → z = p ∨ z = q)
    (hp_mem : p ∈ C ∪ ({p, q} : Set V))
    (hq_mem : q ∈ C ∪ ({p, q} : Set V))
    (hp_deg : (G.induce (C ∪ ({p, q} : Set V))).deg ⟨p, hp_mem⟩ = 2)
    (hq_deg : (G.induce (C ∪ ({p, q} : Set V))).deg ⟨q, hq_mem⟩ = 2)
    (h_int_deg : ∀ (v : V) (hv : v ∈ C),
      (G.induce (C ∪ ({p, q} : Set V))).deg ⟨v, Or.inl hv⟩ = 3)
    (h_size : 2 * Nat.card ↥(C ∪ ({p, q} : Set V)) ≤ Nat.card V + 2)
    (h_other : ∃ u : V, u ∉ C ∧ u ≠ p ∧ u ≠ q) :
    TwoAttachmentGadget G := by
  refine {
    s := C ∪ {p, q}
    p := p
    q := q
    h_ne := hpq
    hp_mem := hp_mem
    hq_mem := hq_mem
    h_deg_p := ?deg_p_goal
    h_deg_q := ?deg_q_goal
    h_deg_rest := ?deg_rest_goal
    h_size := ?size_goal
    h_proper := ?proper_goal
    h_sealed := ?sealed_goal
  }
  case deg_p_goal =>
    convert hp_deg
  case deg_q_goal =>
    convert hq_deg
  case deg_rest_goal =>
    intro ⟨v, hv_s⟩ hv_not_p hv_not_q
    rcases hv_s with hvC | hv_pq
    · convert h_int_deg v hvC
    · rcases hv_pq with rfl | rfl
      · exact False.elim (hv_not_p rfl)
      · exact False.elim (hv_not_q rfl)
  case size_goal =>
    convert h_size
  case proper_goal =>
    obtain ⟨u, hu_not_C, hu_ne_p, hu_ne_q⟩ := h_other
    intro h_univ
    have hu_in_s : u ∈ C ∪ ({p, q} : Set V) := by
      rw [h_univ]
      trivial
    rcases hu_in_s with huC | (rfl | rfl)
    · exact hu_not_C huC
    · exact hu_ne_p rfl
    · exact hu_ne_q rfl
  case sealed_goal =>
    intro v hv_s hv_not_p hv_not_q w hw_adj
    rcases hv_s with hvC | (rfl | rfl)
    · by_cases hwC : w ∈ C
      · exact Or.inl hwC
      · have hw_pq := h_sealed v hvC w hw_adj hwC
        rcases hw_pq with rfl | rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
    · exact False.elim (hv_not_p rfl)
    · exact False.elim (hv_not_q rfl)


/-- A walk in `H` starting inside a set `R` that `H`-edges cannot leave stays inside `R`. -/
lemma reachable_stays {W : Type*} (H : SimpleGraph W) (R : Set W)
    (hR : ∀ a ∈ R, ∀ b, H.Adj a b → b ∈ R) {a b : W}
    (h : H.Reachable a b) (ha : a ∈ R) : b ∈ R := by
  obtain ⟨walk⟩ := h
  revert ha
  induction walk with
  | nil => intro ha; exact ha
  | cons hadj _ ih => intro ha; exact ih (hR _ ha _ hadj)

/-- Component `C` of a 2-cut `{p, q}` where both `p` and `q` have exactly one neighbour in `C`.
    Shifting both ports inward gives a gadget on `C` itself with ports `w`, `w'`. -/
lemma cut_shift_gadget_both
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V)
    (p q : V) (hp_S : p ∈ S) (hq_S : q ∈ S)
    (hS_eq : S = {p, q}) (hnadj_pq : ¬ G.Adj p q)
    (C : Set V)
    (hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S)
    (h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S)
    (s : Set V) (hs_eq : s = C ∪ S)
    (hp_mem : p ∈ s) (hq_mem : q ∈ s)
    (hp_one : (G.induce s).deg ⟨p, hp_mem⟩ = 1)
    (hq_one : (G.induce s).deg ⟨q, hq_mem⟩ = 1)
    (h_size : 2 * Nat.card ↥s ≤ Nat.card V + 2)
    (hBal : NoBalancedBridge G):
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  classical

  have : Fintype C := inferInstance
  have (v : C) : Fintype ((G.induce C).neighborSet v) := Subtype.fintype _

  -- A degree-1 port has a unique neighbour, and it lies in C.
  have h_port : ∀ (x y : V) (hx_s : x ∈ s), S = {x, y} → ¬ G.Adj x y →
      (G.induce s).deg ⟨x, hx_s⟩ = 1 →
      ∃ w, w ∈ C ∧ G.Adj x w ∧ ∀ z ∈ C, G.Adj x z → z = w := by
    intro x y hx_s hSxy hnadj hx_one
    change ((G.induce s).neighborSet ⟨x, hx_s⟩).ncard = 1 at hx_one
    obtain ⟨⟨w, hw_s⟩, hw_uniq⟩ := Set.ncard_eq_one.mp hx_one
    have h_mem : ⟨w, hw_s⟩ ∈ (G.induce s).neighborSet ⟨x, hx_s⟩ := by
      rw [hw_uniq]
      exact Set.mem_singleton _
    have hxw_adj : G.Adj x w := h_mem

    have hw_C : w ∈ C := by
      have hw_or : w ∈ C ∨ w ∈ S := by
        have h : w ∈ s := hw_s
        rwa [hs_eq] at h
      rcases hw_or with hw_C | hw_S
      · exact hw_C
      · exfalso
        rw [hSxy, Set.mem_insert_iff, Set.mem_singleton_iff] at hw_S
        rcases hw_S with hwx | hwy
        · have : G.Adj x x := hwx ▸ hxw_adj
          exact G.irrefl this
        · have : G.Adj x y := hwy ▸ hxw_adj
          exact hnadj this

    refine ⟨w, hw_C, hxw_adj, fun z hz hxz => ?_⟩
    have hz_s : z ∈ s := by rw [hs_eq]; exact Set.mem_union_left S hz
    have hz_mem : (⟨z, hz_s⟩ : s) ∈ (G.induce s).neighborSet ⟨x, hx_s⟩ := hxz
    rw [hw_uniq, Set.mem_singleton_iff] at hz_mem
    exact congrArg Subtype.val hz_mem

  obtain ⟨w, hw_C, hpw_adj, hw_uniq⟩ := h_port p q hp_mem hS_eq hnadj_pq hp_one
  obtain ⟨w', hw'_C, hqw'_adj, hw'_uniq⟩ :=
    h_port q p hq_mem (by rw [hS_eq]; exact Set.pair_comm p q)
      (fun h => hnadj_pq h.symm) hq_one

  have hp_nbr : ∀ v ∈ C, G.Adj v p → v = w := fun v hv h => hw_uniq v hv h.symm
  have hq_nbr : ∀ v ∈ C, G.Adj v q → v = w' := fun v hv h => hw'_uniq v hv h.symm

  -- The two attachment vertices are distinct (else w is a cut vertex).
  have hw_ne : w ≠ w' := by
    intro hww
    have h_third : ∃ z, G.Adj w z ∧ z ≠ p ∧ z ≠ q := by
      by_contra h_none
      have h_sub : G.neighborFinset w ⊆ ({p, q} : Finset V) := by
        intro z hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton]
        by_contra hcon
        exact h_none ⟨z, hz, fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
      have h_card := Finset.card_le_card h_sub
      have h3 : (G.neighborFinset w).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.deg_eq_degree]
        exact h_min.deg_eq w
      have h2 : ({p, q} : Finset V).card ≤ 2 := Finset.card_le_two
      omega
    obtain ⟨z, hwz, hzp, hzq⟩ := h_third
    have hz_C : z ∈ C := by
      by_contra hz_C
      have hz_S := h_sealed_C w hw_C z hwz hz_C
      rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_S
      rcases hz_S with h | h
      · exact hzp h
      · exact hzq h
    have h_pre := minimal_ce_no_cut_vertex G h_min hBal w
    have hz_w : z ∈ ({w}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hwz.ne.symm
    have hp_w : p ∈ ({w}ᶜ : Set V) := Set.mem_compl_singleton_iff.mpr hpw_adj.ne
    have h_reach := h_pre ⟨z, hz_w⟩ ⟨p, hp_w⟩
    have h_R : ∀ a ∈ {a : ↥({w}ᶜ : Set V) | (a : V) ∈ C}, ∀ b,
        (G.induce ({w}ᶜ : Set V)).Adj a b → b ∈ {a : ↥({w}ᶜ : Set V) | (a : V) ∈ C} := by
      intro a ha b hab
      have ha' : (a : V) ∈ C := ha
      have hab' : G.Adj (a : V) (b : V) := hab
      have haw : (a : V) ≠ w := Set.mem_compl_singleton_iff.mp a.2
      show (b : V) ∈ C
      by_contra hbC
      have hbS := h_sealed_C (a : V) ha' (b : V) hab' hbC
      rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hbS
      rcases hbS with hbp | hbq
      · have hap : G.Adj (a : V) p := by rw [← hbp]; exact hab'
        exact haw (hp_nbr _ ha' hap)
      · have haq : G.Adj (a : V) q := by rw [← hbq]; exact hab'
        exact haw ((hq_nbr _ ha' haq).trans hww.symm)
    have hp_C : p ∈ C :=
      reachable_stays (G.induce ({w}ᶜ : Set V))
        {a : ↥({w}ᶜ : Set V) | (a : V) ∈ C} h_R h_reach hz_C
    exact hC_sub hp_C hp_S

  -- Structural facts about the shifted gadget on C.
  have h_proper' : C ≠ Set.univ := by
    intro h_univ
    have hp_C : p ∈ C := by rw [h_univ]; exact Set.mem_univ p
    exact hC_sub hp_C hp_S

  have h_sealed' : ∀ v ∈ C, v ≠ w → v ≠ w' → ∀ z, G.Adj v z → z ∈ C := by
    intro v hv_C hv_ne_w hv_ne_w' z hz_adj
    by_contra hz_C
    have hz_S := h_sealed_C v hv_C z hz_adj hz_C
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hz_S
    rcases hz_S with hzp | hzq
    · have hvp : G.Adj v p := hzp ▸ hz_adj
      exact hv_ne_w (hp_nbr v hv_C hvp)
    · have hvq : G.Adj v q := hzq ▸ hz_adj
      exact hv_ne_w' (hq_nbr v hv_C hvq)

  -- A vertex of C whose only S-neighbour is y has degree 2 in G[C].
  have h_port_deg : ∀ (x y : V) (hx_C : x ∈ C), y ∈ S → G.Adj x y →
    (∀ y' ∈ S, G.Adj x y' → y' = y) →
    (G.induce C).deg ⟨x, hx_C⟩ = 2 := by
      intro x y hx_C hy_S hxy hy_uniq
      refine induced_deg_of_one_exit h_min.deg_eq C hx_C hxy (fun h => hC_sub h hy_S) ?_
      intro a ha hna
      exact hy_uniq a (h_sealed_C x hx_C a ha hna) ha

  have h_deg_w : (G.induce C).deg ⟨w, hw_C⟩ = 2 := by
    refine h_port_deg w p hw_C hp_S hpw_adj.symm ?_
    intro y' hy'_S hwy'
    have hy' := hy'_S
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
    rcases hy' with hyp | hyq
    · exact hyp
    · exfalso
      have hwq : G.Adj w q := hyq ▸ hwy'
      exact hw_ne (hw'_uniq w hw_C hwq.symm)

  have h_deg_w' : (G.induce C).deg ⟨w', hw'_C⟩ = 2 := by
    refine h_port_deg w' q hw'_C hq_S hqw'_adj.symm ?_
    intro y' hy'_S hwy'
    have hy' := hy'_S
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
    rcases hy' with hyp | hyq
    · exfalso
      have hwp : G.Adj w' p := hyp ▸ hwy'
      exact hw_ne (hw_uniq w' hw'_C hwp.symm).symm
    · exact hyq

  have h_card_le : Fintype.card ↥C ≤ Fintype.card ↥s := by
    classical
    rw [← Set.toFinset_card, ← Set.toFinset_card]
    refine Finset.card_le_card ?_
    intro x hx
    rw [Set.mem_toFinset] at hx ⊢
    rw [hs_eq]
    exact Set.mem_union_left S hx

  have h_size' : 2 * Nat.card ↥C ≤ Nat.card V + 2 :=
  (Nat.mul_le_mul_left 2 (Nat.card_le_card_of_injective _ (Set.inclusion_injective
    (hs_eq ▸ Set.subset_union_left : C ⊆ s)))).trans h_size
  refine ⟨TwoAttachmentGadget.ofSealed h_min.deg_eq C w w' hw_C hw'_C hw_ne h_proper'
    h_sealed' h_deg_w h_deg_w' h_size', ?_⟩

  -- Interior nonempty: w has two distinct neighbours in C, at most one is w'.
  obtain ⟨v, hv_C, hv_notin⟩ := nonempty_interior_of_deg_two C hw_C h_deg_w
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_notin
  obtain ⟨hv_ne_w, hv_ne_w'⟩ := hv_notin

  -- You now have your witness `v` with:
  -- hv_C     : v ∈ C
  -- hv_ne_w  : v ≠ w
  -- hv_ne_w' : v ≠ w'
  refine ⟨v, hv_C, ?_⟩
  intro h_mem
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem
  rcases h_mem with hp | hq
  · -- Case v = gadget'.p
    -- Since gadget'.p is definitionally w:
    exact hv_ne_w hp
  · -- Case v = gadget'.q
    -- Since gadget'.q is definitionally w':
    exact hv_ne_w' hq

/-- Given a component C and a 2-cut {p, q} where p has exactly 1 neighbor w in C
    and q has 2 neighbors in C, shifting the cut to {w, q} on C ∪ {q} yields
    a valid TwoAttachmentGadget. -/
lemma cut_shift_gadget [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) (p q : V) (hp_S : p ∈ S) (hq_S : q ∈ S) (hpq_ne : p ≠ q)
    (hS_eq : S = {p, q}) (hnadj_pq : ¬ G.Adj p q)
    (C : Set V)
    (hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S)
    (h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S)
    (s : Set V) (hs_eq : s = C ∪ S)
    (hp_mem : p ∈ s) (hq_mem : q ∈ s)
    (hp_one : (G.induce s).deg ⟨p, hp_mem⟩ = 1)
    (hq_two : (G.induce s).deg ⟨q, hq_mem⟩ = 2)
    (h_size : 2 * Nat.card ↥s ≤ Nat.card V + 2) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by

  have hp_one_fin : ((G.induce s).neighborFinset ⟨p, hp_mem⟩).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have h := hp_one
    change Nat.card ↑((SimpleGraph.induce s G).neighborSet ⟨p, hp_mem⟩) = 1 at h
    rwa [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
  obtain ⟨⟨w, hw_s⟩, hw_uniq⟩ := Finset.card_eq_one.mp hp_one_fin
  have hw_adj : (G.induce s).Adj ⟨p, hp_mem⟩ ⟨w, hw_s⟩ := by
    have h_mem : ⟨w, hw_s⟩ ∈ (G.induce s).neighborFinset ⟨p, hp_mem⟩ := by
      rw [hw_uniq]
      exact Finset.mem_singleton_self _
    exact (SimpleGraph.mem_neighborFinset _ _ _).mp h_mem
  have hpw_adj : G.Adj p w := hw_adj

  -- Prove w ∈ C without 'rfl' to protect identifier p
  have hw_C : w ∈ C := by
    have hw_or : w ∈ C ∨ w ∈ S := by
      have h : w ∈ s := hw_s
      rwa [hs_eq] at h
    rcases hw_or with hw_C | hw_S
    · exact hw_C
    · exfalso
      have hw_pq : w = p ∨ w = q := by
        have h := hw_S
        rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases hw_pq with hwp | hwq
      · have : G.Adj p p := hwp ▸ hpw_adj
        exact G.irrefl this
      · have : G.Adj p q := hwq ▸ hpw_adj
        exact hnadj_pq this

  let s' : Set V := C ∪ {q}
  have : Fintype s' := Subtype.fintype _
  have (v : s') : Fintype ((G.induce s').neighborSet v) := Subtype.fintype _

  have hw_s' : w ∈ s' := Set.mem_union_left {q} hw_C
  have hq_s' : q ∈ s' := Set.mem_union_right C (Set.mem_singleton q)
  have hw_ne_q : w ≠ q := fun h => (hC_sub hw_C) (h ▸ hq_S)

  have h_proper' : s' ≠ Set.univ := by
    intro h_univ
    have hp_s' : p ∈ s' := by rw [h_univ]; exact Set.mem_univ p
    have hp_or : p ∈ C ∨ p ∈ ({q} : Set V) := hp_s'
    rcases hp_or with hp_C | hp_eq_q
    · exact (hC_sub hp_C) hp_S
    · rw [Set.mem_singleton_iff] at hp_eq_q
      exact hpq_ne hp_eq_q

  have h_sealed' : ∀ v ∈ s', v ≠ w → v ≠ q → ∀ z, G.Adj v z → z ∈ s' := by
    intro v hv_s' hv_ne_w hv_ne_q z hz_adj
    have hv_C : v ∈ C := by
      have hv_or : v ∈ C ∨ v ∈ ({q} : Set V) := hv_s'
      rcases hv_or with hv_C | hv_q
      · exact hv_C
      · rw [Set.mem_singleton_iff] at hv_q
        exact False.elim (hv_ne_q hv_q)
    by_cases hz_C : z ∈ C
    · exact Set.mem_union_left {q} hz_C
    · have hz_S := h_sealed_C v hv_C z hz_adj hz_C
      have hz_pq : z = p ∨ z = q := by
        have h := hz_S
        rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases hz_pq with hzp | hzq
      · exfalso
        have hz_adj' : G.Adj v p := hzp ▸ hz_adj
        have hv_s : v ∈ s := by rw [hs_eq]; exact Set.mem_union_left S hv_C
        have hz_mem : (⟨v, hv_s⟩ : s) ∈ (G.induce s).neighborFinset ⟨p, hp_mem⟩ :=
          (SimpleGraph.mem_neighborFinset _ _ _).mpr hz_adj'.symm
        rw [hw_uniq, Finset.mem_singleton] at hz_mem
        have : v = w := congrArg Subtype.val hz_mem
        exact hv_ne_w this
      · exact Set.mem_union_right C (hzq ▸ Set.mem_singleton q)


  have h_deg_w' : (G.induce s').deg ⟨w, hw_s'⟩ = 2 := by
    have h_p_not : p ∉ s' := by
      intro h
      rcases h with hp_C | hp_q
      · exact (hC_sub hp_C) hp_S
      · exact hpq_ne (Set.mem_singleton_iff.mp hp_q)
    refine induced_deg_of_one_exit h_min.deg_eq s' hw_s' hpw_adj.symm h_p_not ?_
    intro a ha hna
    -- a ∉ s' = C ∪ {q}, so a ∉ C and a ≠ q
    have ha_C : a ∉ C := fun h => hna (Set.mem_union_left {q} h)
    have ha_S := h_sealed_C w hw_C a ha ha_C
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at ha_S
    rcases ha_S with hap | haq
    · exact hap
    · exact absurd (Set.mem_union_right C (haq ▸ Set.mem_singleton q)) hna

  have h_deg_q : (SimpleGraph.induce s' G).deg ⟨q, hq_s'⟩ = 2 := by
    -- 1. Inclusion s' ⊆ s
    have hs'_sub_s : ∀ ⦃x⦄, x ∈ s' → x ∈ s := by
      intro x hx
      rw [hs_eq]
      rcases hx with hxC | hxq
      · exact Or.inl hxC
      · have : x = q := Set.mem_singleton_iff.mp hxq
        subst this
        exact Or.inr hq_S

    -- 2. Any neighbor of q in s lies in s' (since ¬G.Adj p q and no loops)
    have h_s_to_s' : ∀ z ∈ s, G.Adj q z → z ∈ s' := by
      intro z hz hadj
      have hz_cases : z ∈ C ∨ z ∈ S := by
        rw [hs_eq] at hz
        exact hz
      rcases hz_cases with hzC | hzS
      · exact Or.inl hzC
      · rw [hS_eq] at hzS
        rcases Set.mem_insert_iff.mp hzS with rfl | hzq
        · exact False.elim (hnadj_pq hadj.symm)
        · exact Or.inr hzq

    -- 3. Equivalence of neighbor sets
    have h_eq : (SimpleGraph.induce s' G).deg ⟨q, hq_s'⟩ = (SimpleGraph.induce s G).deg ⟨q, hq_mem⟩ := by
      change Nat.card ↑((SimpleGraph.induce s' G).neighborSet ⟨q, hq_s'⟩) =
             Nat.card ↑((SimpleGraph.induce s G).neighborSet ⟨q, hq_mem⟩)
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card]
      apply Fintype.card_congr
      exact {
        toFun := fun a => ⟨⟨a.1.1, hs'_sub_s a.1.2⟩, a.2⟩
        invFun := fun b => ⟨⟨b.1.1, h_s_to_s' b.1.1 b.1.2 b.2⟩, b.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
      }

    -- 4. Substitute hq_two : (G.induce s).deg ⟨q, hq_mem⟩ = 2
    rw [h_eq, hq_two]
  have h_sub : s' ⊆ s := by
    intro x hx
    rcases hx with hxC | hxq
    · rw [hs_eq]
      exact Set.mem_union_left S hxC
    · rw [hs_eq]
      have hq_eq : x = q := Set.mem_singleton_iff.mp hxq
      subst hq_eq
      exact Set.mem_union_right C hq_S

  have hs'_sub_s : s' ⊆ s := by
    intro x hx
    rw [hs_eq]
    rcases hx with hxC | hxq
    · exact Or.inl hxC
    · have : x = q := Set.mem_singleton_iff.mp hxq
      subst this; exact Or.inr hq_S

  have h_size' : 2 * Nat.card ↥s' ≤ Nat.card V + 2 :=
    (Nat.mul_le_mul_left 2
      (Nat.card_le_card_of_injective _ (Set.inclusion_injective hs'_sub_s))).trans h_size

  refine ⟨TwoAttachmentGadget.ofSealed h_min.deg_eq s' w q hw_s' hq_s' hw_ne_q h_proper'
    h_sealed' h_deg_w' h_deg_q h_size', ?_⟩

  -- Interior nonemptiness: q has 2 neighbors in C; at least one is not w
  have h_card_2 : ((G.induce s).neighborFinset ⟨q, hq_mem⟩).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    have h := hq_two
    change Nat.card ↑((SimpleGraph.induce s G).neighborSet ⟨q, hq_mem⟩) = 2 at h
    rwa [Nat.card_eq_fintype_card, SimpleGraph.card_neighborSet_eq_degree] at h
  obtain ⟨⟨v1, hv1_s⟩, ⟨v2, hv2_s⟩, hv1_mem, hv2_mem, hv12_ne⟩ :=
    Finset.one_lt_card_iff.mp (by omega : 1 < ((G.induce s).neighborFinset ⟨q, hq_mem⟩).card)

  have hv1_adj : (G.induce s).Adj ⟨q, hq_mem⟩ ⟨v1, hv1_s⟩ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp hv1_mem
  have hv2_adj : (G.induce s).Adj ⟨q, hq_mem⟩ ⟨v2, hv2_s⟩ :=
    (SimpleGraph.mem_neighborFinset _ _ _).mp hv2_mem

  have hv1_adj_G : G.Adj q v1 := hv1_adj
  have hv2_adj_G : G.Adj q v2 := hv2_adj

  have hv12_val_ne : v1 ≠ v2 := fun h => hv12_ne (Subtype.ext h)

  have hv1_in_C : v1 ∈ C := by
    have h_or : v1 ∈ C ∨ v1 ∈ S := by
      have h : v1 ∈ C ∪ S := by rw [← hs_eq]; exact hv1_s
      exact h
    rcases h_or with hC | hS
    · exact hC
    · exfalso
      have hpq : v1 = p ∨ v1 = q := by
        have h := hS
        rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases hpq with hap | haq
      · have : G.Adj q p := hap ▸ hv1_adj_G
        exact hnadj_pq this.symm
      · have : G.Adj q q := haq ▸ hv1_adj_G
        exact G.irrefl this

  have hv2_in_C : v2 ∈ C := by
    have h_or : v2 ∈ C ∨ v2 ∈ S := by
      have h : v2 ∈ C ∪ S := by rw [← hs_eq]; exact hv2_s
      exact h
    rcases h_or with hC | hS
    · exact hC
    · exfalso
      have hpq : v2 = p ∨ v2 = q := by
        have h := hS
        rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
      rcases hpq with hap | haq
      · have : G.Adj q p := hap ▸ hv2_adj_G
        exact hnadj_pq this.symm
      · have : G.Adj q q := haq ▸ hv2_adj_G
        exact G.irrefl this

  by_cases hv1_eq_w : v1 = w
  · refine ⟨v2, ?_⟩
    have hv2_s' : v2 ∈ s' := Set.mem_union_left {q} hv2_in_C
    have hv2_ne_w : v2 ≠ w := fun h => hv12_val_ne (hv1_eq_w.trans h.symm)
    have hv2_ne_q : v2 ≠ q := fun h => (hC_sub hv2_in_C) (h ▸ hq_S)
    refine ⟨hv2_s', fun h => ?_⟩
    have h_or : v2 = w ∨ v2 = q := by
      have h' := h
      rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
    rcases h_or with h2w | h2q
    · exact hv2_ne_w h2w
    · exact hv2_ne_q h2q
  · refine ⟨v1, ?_⟩
    have hv1_s' : v1 ∈ s' := Set.mem_union_left {q} hv1_in_C
    have hv1_ne_q : v1 ≠ q := fun h => (hC_sub hv1_in_C) (h ▸ hq_S)
    refine ⟨hv1_s', fun h => ?_⟩
    have h_or : v1 = w ∨ v1 = q := by
      have h' := h
      rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
    rcases h_or with h1w | h1q
    · exact hv1_eq_w h1w
    · exact hv1_ne_q h1q


lemma exists_gadget_of_component
    {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (hBal : NoBalancedBridge G)
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) (p q : V) (hpq_ne : p ≠ q) (hS_eq : S = {p, q})
    (hp_S : p ∈ S) (hq_S : q ∈ S)
    (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
    (h_sealed_K : ∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S)
    (u_in : V) (hu_in : u_in ∈ K)
    (u_out : V) (hu_out_Sc : u_out ∈ Sᶜ) (hu_out_not_K : u_out ∉ K)
    (h_size_K : 2 * Nat.card ↥(K ∪ S) ≤ Nat.card V + 2)
    (port_degree_ne_three : ∀ x ∈ S, ∀ (hx : x ∈ K ∪ S),
      (G.induce (K ∪ S)).deg ⟨x, hx⟩ ≠ 3)
    (port_has_neighbor : ∀ x ∈ S, ∃ w ∈ K, G.Adj x w) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  let s : Set V := K ∪ S
  have hp_mem : p ∈ s := Set.mem_union_right K hp_S
  have hq_mem : q ∈ s := Set.mem_union_right K hq_S

  have h_other : ∃ u, u ∉ K ∧ u ≠ p ∧ u ≠ q := by
    refine ⟨u_out, hu_out_not_K, ?_, ?_⟩
    · rintro rfl; exact hu_out_Sc hp_S
    · rintro rfl; exact hu_out_Sc hq_S

  have h_int_deg : ∀ (v : V) (hv : v ∈ K),
      (G.induce (K ∪ ({p, q} : Set V))).deg ⟨v, Set.mem_union_left _ hv⟩ = 3 := by
    intro v hv
    have hv_U : v ∈ K ∪ ({p, q} : Set V) := Set.mem_union_left _ hv
    have h_closed : ∀ w, G.Adj v w → w ∈ K ∪ ({p, q} : Set V) := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Set.mem_union_left _ hwK
      · have hwS := h_sealed_K v hv w hw hwK
        rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hwS
        exact Set.mem_union_right _ hwS
    have h_ind := induced_deg_of_sealed (K ∪ {p, q}) v hv_U h_closed
    have h_final := h_ind.trans (h_min.deg_eq v)
    convert h_final

  have h_sealed_make : ∀ w ∈ K, ∀ z, G.Adj w z → z ∉ K → z = p ∨ z = q := by
    intro w hw z hz hznK
    have hzS := h_sealed_K w hw z hz hznK
    rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS

  by_cases hadj_pq : G.Adj p q
  · -- Subcase 1: p adjacent to q -> both degrees = 2
    have h_pdn : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
        ∀ (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).deg ⟨x, hx⟩ ≠ 3 :=
      fun x _ hx_S _ _ hx => port_degree_ne_three x hx_S hx
    have h_phn : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
        ∃ w ∈ K, G.Adj x w :=
      fun x _ hx_S _ _ => port_has_neighbor x hx_S

    have hp_deg2 := two_cut_adjacent_port_degree_two h_min.deg_eq S p q hS_eq
      K hK_sub port_degree_ne_three port_has_neighbor
      p q hp_S hq_S hadj_pq (Or.inr (by simp))

    have hq_deg2 := two_cut_adjacent_port_degree_two h_min.deg_eq S p q hS_eq
      K hK_sub port_degree_ne_three port_has_neighbor
      q p hq_S hp_S hadj_pq.symm (Or.inr (by simp))

    have h_size' : 2 * Nat.card ↥(K ∪ ({p, q} : Set V)) ≤ Nat.card V + 2 := by
      rw [← hS_eq]
      exact h_size_K
    -- USE HELPER 1: make_two_attachment_gadget
    let E := make_two_attachment_gadget K p q hpq_ne
      (fun h => (hK_sub h) hp_S) (fun h => (hK_sub h) hq_S)
      h_sealed_make (Or.inr (by simp)) (Or.inr (by simp))
      hp_deg2 hq_deg2 h_int_deg h_size' h_other
    refine ⟨E, ⟨u_in, ?_⟩⟩
    rw [Set.mem_sdiff]
    refine ⟨Or.inl hu_in, ?_⟩
    intro h_pq
    rcases Set.mem_insert_iff.mp h_pq with rfl | h_q
    · exact (hK_sub hu_in) hp_S
    · have h_eq : u_in = q := Set.mem_singleton_iff.mp h_q
      subst h_eq
      exact (hK_sub hu_in) hq_S

  · -- Subcase 2: ¬G.Adj p q
    have h_deg_p_pos : 0 < (G.induce s).deg ⟨p, hp_mem⟩ := by
      obtain ⟨w, hw_K, hpw_adj⟩ := port_has_neighbor p hp_S
      have hw_s : w ∈ s := Set.mem_union_left S hw_K
      change 0 < ((G.induce s).neighborSet ⟨p, hp_mem⟩).ncard
      rw [Set.ncard_pos]
      exact ⟨⟨w, hw_s⟩, hpw_adj⟩

    have h_deg_q_pos : 0 < (G.induce s).deg ⟨q, hq_mem⟩ := by
      obtain ⟨w, hw_K, hqw_adj⟩ := port_has_neighbor q hq_S
      have hw_s : w ∈ s := Set.mem_union_left S hw_K
      change 0 < ((G.induce s).neighborSet ⟨q, hq_mem⟩).ncard
      rw [Set.ncard_pos]
      exact ⟨⟨w, hw_s⟩, hqw_adj⟩

    have h_deg_p_le3 : (G.induce s).deg ⟨p, hp_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).deg ⟨p, hp_mem⟩ ≤ G.deg p := by
        change ((G.induce s).neighborSet ⟨p, hp_mem⟩).ncard ≤ (G.neighborSet p).ncard
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective
          (fun (w : (G.induce s).neighborSet ⟨p, hp_mem⟩) => (⟨w.1.1, w.2⟩ : G.neighborSet p))
          (by
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            have huv : u = v := Subtype.ext_iff.mp h
            subst huv
            rfl)
      rw [h_min.deg_eq p] at h_le; exact h_le

    have h_deg_q_le3 : (G.induce s).deg ⟨q, hq_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).deg ⟨q, hq_mem⟩ ≤ G.deg q := by
        change ((G.induce s).neighborSet ⟨q, hq_mem⟩).ncard ≤ (G.neighborSet q).ncard
        rw [← Nat.card_coe_set_eq, ← Nat.card_coe_set_eq]
        exact Nat.card_le_card_of_injective
          (fun (w : (G.induce s).neighborSet ⟨q, hq_mem⟩) => (⟨w.1.1, w.2⟩ : G.neighborSet q))
          (by
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            have huv : u = v := Subtype.ext_iff.mp h
            subst huv
            rfl)
      rw [h_min.deg_eq q] at h_le; exact h_le

    have h_deg_p_ne3 := port_degree_ne_three p hp_S
    have h_deg_q_ne3 := port_degree_ne_three q hq_S

    have hs_eq : s = K ∪ ({p, q} : Set V) := by
      change K ∪ S = K ∪ {p, q}
      rw [hS_eq]

    -- Branch directly on the set expected by the gadget:
    let s_target : Set V := K ∪ ({p, q} : Set V)
    have hp_mem' : p ∈ s_target := Or.inr (Set.mem_insert p {q})
    have hq_mem' : q ∈ s_target := Or.inr (Set.mem_insert_of_mem p (Set.mem_singleton q))

    by_cases h_both_two : (G.induce s_target).deg ⟨p, hp_mem'⟩ = 2 ∧
                          (G.induce s_target).deg ⟨q, hq_mem'⟩ = 2
    · obtain ⟨hp_deg2', hq_deg2'⟩ := h_both_two
      have hs_eq' : s = K ∪ ({p, q} : Set V) := by
        change K ∪ S = K ∪ {p, q}
        rw [hS_eq]

      have h_size' : 2 * Nat.card ↥(K ∪ ({p, q} : Set V)) ≤ Nat.card V + 2 := by
        have h := h_size_K
        rw [hS_eq] at h
        convert h

      -- USE HELPER 1: make_two_attachment_gadget on (2, 2) side
      let E := make_two_attachment_gadget K p q hpq_ne
        (fun h => (hK_sub h) hp_S) (fun h => (hK_sub h) hq_S)
        h_sealed_make (Or.inr (by simp)) (Or.inr (by simp))
        hp_deg2' hq_deg2' h_int_deg h_size' h_other
      refine ⟨E, ⟨u_in, ?_⟩⟩
      rw [Set.mem_sdiff]
      refine ⟨Or.inl hu_in, ?_⟩
      intro h_pq
      rcases Set.mem_insert_iff.mp h_pq with rfl | h_q
      · exact (hK_sub hu_in) hp_S
      · have h_eq : u_in = q := Set.mem_singleton_iff.mp h_q
        subst h_eq
        exact (hK_sub hu_in) hq_S

    · push Not at h_both_two
      have h_deg_p_ne3 := port_degree_ne_three p hp_S hp_mem
      have h_deg_q_ne3 := port_degree_ne_three q hq_S hq_mem
      have h_ne3_p : (SimpleGraph.induce s G).deg ⟨p, hp_mem⟩ ≠ 3 := h_deg_p_ne3
      have h_ne3_q : (SimpleGraph.induce s G).deg ⟨q, hq_mem⟩ ≠ 3 := h_deg_q_ne3

      have hp_cases : (G.induce s).deg ⟨p, hp_mem⟩ = 1 ∨ (G.induce s).deg ⟨p, hp_mem⟩ = 2 := by
        have h1 := h_deg_p_pos
        have h2 := h_deg_p_le3
        have h3 := h_ne3_p
        omega

      have hq_cases : (G.induce s).deg ⟨q, hq_mem⟩ = 1 ∨ (G.induce s).deg ⟨q, hq_mem⟩ = 2 := by
        have h1 := h_deg_q_pos
        have h2 := h_deg_q_le3
        have h3 := h_ne3_q
        omega

      rcases hp_cases with hp1 | hp2
      · rcases hq_cases with hq1 | hq2
        · -- Both degrees = 1: shift both ports into K
          have : Nonempty V := ⟨p⟩
          have h_size_s : 2 * Nat.card ↑s ≤ Nat.card V + 2 := by
            convert h_size_K using 2
          exact cut_shift_gadget_both h_min S p q hp_S hq_S hS_eq hadj_pq
            K hK_sub h_sealed_K s rfl hp_mem hq_mem hp1 hq1 h_size_s hBal

        · -- Deg p = 1, Deg q = 2: cut-shift on p
          have : Nonempty V := ⟨p⟩
          exact cut_shift_gadget G h_min S p q hp_S hq_S hpq_ne hS_eq hadj_pq
            K hK_sub h_sealed_K s (by rw [hs_eq, hS_eq]) hp_mem hq_mem hp1 hq2 h_size_K

      · -- Subcase: deg p = 2
        rcases hq_cases with hq1 | hq2
        · -- deg q = 1, deg p = 2: cut-shift on q, roles swapped
          have : Nonempty V := ⟨p⟩
          have hS_eq' : S = {q, p} := by rw [hS_eq]; exact Set.pair_comm p q
          exact cut_shift_gadget G h_min S q p hq_S hp_S hpq_ne.symm hS_eq'
            (fun h => hadj_pq h.symm) K hK_sub h_sealed_K s rfl
            hq_mem hp_mem hq1 hp2 h_size_K

        · -- both degree 2: contradicts h_both_two
          exfalso
          have hp2' : (G.induce s_target).deg ⟨p, hp_mem'⟩ = 2 := by
            convert hp2 <;> exact hs_eq.symm
          have hq2' : (G.induce s_target).deg ⟨q, hq_mem'⟩ = 2 := by
            convert hq2 <;> exact hs_eq.symm
          exact h_both_two hp2' hq2'

lemma exists_smaller_side_of_two_cut
    {V : Type*} [Fintype V]
    (S : Set V) [Fintype S] (hS : Fintype.card S = 2)
    (C : Set V) [Fintype C] (hC : C ⊆ Sᶜ)
    [Fintype ↥((Sᶜ \ C) ∪ S)] [Fintype ↥(C ∪ S)] :
    2 * Fintype.card ↥(C ∪ S) ≤ Fintype.card V + 2 ∨
    2 * Fintype.card ↥((Sᶜ \ C) ∪ S) ≤ Fintype.card V + 2 := by
  have h_sum := two_cut_partition_card_sum S hS C hC
  omega

/-- If `K` is closed under adjacency away from `y`, and `H - y` is preconnected,
    then `K` contains every vertex other than `y` as soon as it contains one. -/
lemma mem_of_preconnected_compl_singleton {W : Type*} (H : SimpleGraph W) (y : W)
    (h_pre : (H.induce ({y}ᶜ : Set W)).Preconnected)
    (K : Set W) (h_closed : ∀ z ∈ K, ∀ v, v ≠ y → H.Adj z v → v ∈ K)
    {u x : W} (hu : u ∈ K) (hu_ne : u ≠ y) (hx_ne : x ≠ y) : x ∈ K := by
  have h_R : ∀ a ∈ {a : ↥({y}ᶜ : Set W) | (a : W) ∈ K}, ∀ b,
      (H.induce ({y}ᶜ : Set W)).Adj a b →
      b ∈ {a : ↥({y}ᶜ : Set W) | (a : W) ∈ K} :=
    fun a ha b hab => h_closed a.1 ha b.1 b.2 hab
  exact reachable_stays (H.induce ({y}ᶜ : Set W)) _ h_R
    (h_pre ⟨u, hu_ne⟩ ⟨x, hx_ne⟩) hu


section NeedsBal
variable {V : Type u} [Fintype V] {G : SimpleGraph V}
  (h_min : IsCubicMinimalCounterExample G) (hBal : NoBalancedBridge G)
include hBal

public theorem exists_gadget_of_cut [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V)
    (hS_card : S.ncard ≤ 2)
    (h_disc : ¬(G.induce Sᶜ).Preconnected) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  have h_no_cut_vertex := minimal_ce_no_cut_vertex G h_min hBal
  have h_conn := minimal_counterexample_connected G h_min
  classical
  have : Fintype S := Fintype.ofFinite S
  have hS_card' : Fintype.card S ≤ 2 := by
    rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hS_card

  -- Rule out |S| < 2
  have hS_card_eq : Fintype.card ↥S = 2 := by
    by_contra h_ne
    have h_lt : Fintype.card ↥S < 2 := by omega
    interval_cases h : (Fintype.card ↥S)
    · have : IsEmpty ↥S := Fintype.card_eq_zero_iff.mp h
      have h_empty : S = ∅ := Set.eq_empty_of_isEmpty S
      have h_univ : (Sᶜ : Set V) = Set.univ := by rw [h_empty, Set.compl_empty]
      rw [h_univ] at h_disc; apply h_disc
      intro ⟨x, _⟩ ⟨y, _⟩
      obtain ⟨walk⟩ := h_conn.preconnected x y
      let φ : G →g G.induce (Set.univ : Set V) := {
        toFun := fun v => ⟨v, Set.mem_univ v⟩
        map_rel' := fun hadj => hadj
      }
      exact ⟨walk.map φ⟩
    · obtain ⟨⟨v, hv_S⟩, hv_uniq⟩ := Fintype.card_eq_one_iff.mp h
      have hS_eq : S = {v} := by
        ext z
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hz
          exact congrArg Subtype.val (hv_uniq ⟨z, hz⟩)
        · rintro rfl
          exact hv_S
      rw [hS_eq] at h_disc
      exact h_disc (h_no_cut_vertex v)

  obtain ⟨p_sub, q_sub, hpq_sub_ne⟩ : ∃ p q : ↥S, p ≠ q := by
    have : 1 < Fintype.card ↥S := by rw [hS_card_eq]; omega
    exact Fintype.one_lt_card_iff.mp this

  let p : V := p_sub.1
  let q : V := q_sub.1
  have hp_S : p ∈ S := p_sub.2
  have hq_S : q ∈ S := q_sub.2
  have hpq_ne : p ≠ q := fun h => hpq_sub_ne (Subtype.ext h)

  have hS_eq : S = {p, q} := by
    ext z; constructor
    · intro hz
      by_contra hz_not
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
      obtain ⟨hz_p, hz_q⟩ := hz_not
      have h_zp : (⟨z, hz⟩ : ↥S) ≠ p_sub := fun h => hz_p (congrArg Subtype.val h)
      have h_zq : (⟨z, hz⟩ : ↥S) ≠ q_sub := fun h => hz_q (congrArg Subtype.val h)
      have h_card_3 : ({p_sub, q_sub, (⟨z, hz⟩ : ↥S)} : Finset ↥S).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have h_le := Finset.card_le_univ ({p_sub, q_sub, ⟨z, hz⟩} : Finset ↥S)
      rw [h_card_3, hS_card_eq] at h_le; omega
    · rintro (rfl | rfl) <;> assumption

  obtain ⟨⟨u1, hu1_Sc⟩, ⟨u2, hu2_Sc⟩, h_not_reach⟩ :
      ∃ u1 u2 : ↥(Sᶜ : Set V), ¬ (G.induce (Sᶜ : Set V)).Reachable u1 u2 := by
    by_contra h_all; push Not at h_all; exact h_disc (fun x y => h_all x y)

  let C_sub : Set ↥(Sᶜ : Set V) := {w | (G.induce (Sᶜ : Set V)).Reachable ⟨u1, hu1_Sc⟩ w}
  let C : Set V := {x | ∃ (hx : x ∈ Sᶜ), (⟨x, hx⟩ : ↥(Sᶜ : Set V)) ∈ C_sub}
  have hu1_in_C : u1 ∈ C := ⟨hu1_Sc, SimpleGraph.Reachable.refl _⟩
  have hu2_notin_C : u2 ∉ C := fun ⟨_, h_reach⟩ => h_not_reach h_reach

  have h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S := by
    intro w ⟨hw_Sc, hw_reach⟩ z h_adj hz_not_C
    by_contra hz_not_S
    have hz_Sc : z ∈ (Sᶜ : Set V) := hz_not_S
    have h_adj_sub : (G.induce (Sᶜ : Set V)).Adj ⟨w, hw_Sc⟩ ⟨z, hz_Sc⟩ := h_adj
    exact hz_not_C ⟨hz_Sc, hw_reach.trans h_adj_sub.reachable⟩

  have hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S := fun _ hx => hx.1


  -- USE HELPER 4: exists_smaller_side_of_two_cut chooses the gadget side
  have h_small_choices := exists_smaller_side_of_two_cut S hS_card_eq C hC_sub

  let D : Set V := Sᶜ \ C
  have hD_sub : ∀ ⦃x : V⦄, x ∈ D → x ∉ S := fun _ hx => hx.1
  have h_sealed_D : ∀ w ∈ D, ∀ z : V, G.Adj w z → z ∉ D → z ∈ S := by
    intro w hw z hadj hz_not_D
    by_contra hz_not_S
    have hz_Sc : z ∈ Sᶜ := hz_not_S
    have hz_C : z ∈ C := by
      by_contra hz_not_C
      exact hz_not_D ⟨hz_Sc, hz_not_C⟩
    have hw_in_S : w ∈ S := h_sealed_C z hz_C w hadj.symm hw.2
    exact hw.1 hw_in_S
  have hu2_in_D : u2 ∈ D := ⟨hu2_Sc, hu2_notin_C⟩
  have hu1_notin_D : u1 ∉ D := fun h => h.2 hu1_in_C

  -- General port reachability lemmas (unchanged from monolith)
  have port_degree_ne_three_gen :
    ∀ (K : Set V),
      (∀ ⦃x : V⦄, x ∈ K → x ∉ S) →
      (∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S) →
      ∀ (u_other : V), u_other ∈ Sᶜ → u_other ∉ K →
      ∀ x ∈ S, ∀ (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).deg ⟨x, hx⟩ ≠ 3 := by
    intro K hK_sub h_sealed u_other hu_other_Sc hu_other_not_K x hx_S hx h_deg3
    let sK : Set V := K ∪ S
    let emb : (G.induce sK).neighborSet ⟨x, hx⟩ ↪ G.neighborSet x :=
      ⟨fun w => ⟨w.1.1, w.2⟩, by
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        have huv : u = v := congrArg Subtype.val h
        ext; exact huv⟩
    have h_card_s : Fintype.card ((G.induce sK).neighborSet ⟨x, hx⟩) = 3 := by
      have h3 := h_deg3
      rw [SimpleGraph.deg_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree] at h3
      exact h3
    have h_card_G : Fintype.card (G.neighborSet x) = 3 := by
      have h3 : G.deg x = 3 := h_min.deg_eq x
      rw [SimpleGraph.deg_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree] at h3
      exact h3
    have h_bij : Function.Bijective ⇑emb :=
      (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, by rw [h_card_s, h_card_G]⟩
    have h_all_in_s : ∀ w : V, G.Adj x w → w ∈ sK := by
      intro w hadj
      obtain ⟨⟨⟨v, hv⟩, _⟩, heq⟩ := h_bij.surjective ⟨w, hadj⟩
      have : v = w := congrArg Subtype.val heq
      subst this; exact hv

    let D_comp : Set V := Sᶜ \ K
    have hu_other_D : u_other ∈ D_comp := ⟨hu_other_Sc, hu_other_not_K⟩

    have h_no_adj_D : ∀ w ∈ D_comp, ¬ G.Adj w x := by
      intro w hw hadj
      have hw_s := h_all_in_s w hadj.symm
      rcases hw_s with (hw_K | hw_S)
      · exact hw.2 hw_K
      · exact hw.1 hw_S
    obtain ⟨y, hy_S, hxy⟩ : ∃ y ∈ S, x ≠ y := by
      have hx' := hx_S
      rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with h | h
      · exact ⟨q, hq_S, by rw [h]; exact hpq_ne⟩
      · exact ⟨p, hp_S, by rw [h]; exact hpq_ne.symm⟩
    have h_closed_in_D : ∀ w ∈ D_comp, ∀ z : V, z ≠ y → G.Adj w z → z ∈ D_comp := by
      intro w hw z hz_ne_y hadj
      by_contra hz_not_D
      by_cases hz_S : z ∈ S
      · rw [hS_eq] at hz_S hx_S hy_S
        have hz_eq_x : z = x := by
          rcases hz_S with (rfl | rfl) <;> rcases hy_S with (rfl | rfl) <;> rcases hx_S with (rfl | rfl)
          all_goals first | contradiction | rfl
        subst hz_eq_x
        exact h_no_adj_D w hw hadj
      · have hz_Sc : z ∈ Sᶜ := hz_S
        have hz_K : z ∈ K := by
          by_contra h_not_K
          exact hz_not_D ⟨hz_Sc, h_not_K⟩
        have hw_Sc : w ∈ Sᶜ := hw.1
        have hw_in_K : w ∈ K := by
          by_contra hw_not_K
          exact hw_Sc (h_sealed z hz_K w hadj.symm hw_not_K)
        exact hw.2 hw_in_K

    have hu_other_ne_y : u_other ≠ y := fun h => hu_other_D.1 (h ▸ hy_S)


    have hx_ne_y : (x : V) ≠ y := hxy
    have hx_not_D : x ∉ D_comp := fun hx_D => hx_D.1 hx_S

    have hx_in_D : x ∈ D_comp :=
      mem_of_preconnected_compl_singleton G y (h_no_cut_vertex y) D_comp
        h_closed_in_D hu_other_D hu_other_ne_y hxy

    exact hx_not_D hx_in_D

  have port_has_neighbor_gen :
    ∀ (K : Set V),
      (∀ ⦃x : V⦄, x ∈ K → x ∉ S) →
      (∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S) →
      ∀ (u_in : V), u_in ∈ K → u_in ∈ Sᶜ →   -- keep whatever your current middle arguments are
      ∀ x ∈ S, ∃ w ∈ K, G.Adj x w := by
    intro K hK_sub h_sealed u_in hu_in hu_in_Sc x hx_S
    obtain ⟨y, hy_S, hxy⟩ : ∃ y ∈ S, x ≠ y := by
      have hx' := hx_S
      rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hx'
      rcases hx' with h | h
      · exact ⟨q, hq_S, by rw [h]; exact hpq_ne⟩
      · exact ⟨p, hp_S, by rw [h]; exact hpq_ne.symm⟩
    -- rest of the old proof unchanged
    by_contra h_none
    push Not at h_none
    have h_closed : ∀ z ∈ K, ∀ v : V, v ≠ y → G.Adj z v → v ∈ K := by
      intro z hz v hv_ne_y hadj_zv
      by_contra hv_not_K
      have hv_S := h_sealed z hz v hadj_zv hv_not_K
      rw [hS_eq] at hv_S hx_S hy_S
      have hz_eq_x : v = x := by
        rcases hv_S with (rfl | rfl) <;> rcases hy_S with (rfl | rfl) <;> rcases hx_S with (rfl | rfl)
        all_goals first | contradiction | rfl
      subst hz_eq_x
      exact h_none z hz hadj_zv.symm

    have hu_in_ne_y : u_in ≠ y := fun h => hu_in_Sc (h ▸ hy_S)
    have hx_not_K : x ∉ K := fun hx_K => (hK_sub hx_K) hx_S
    exact hx_not_K
      (mem_of_preconnected_compl_singleton G y (h_no_cut_vertex y) K h_closed
        hu_in hu_in_ne_y hxy)

  rcases h_small_choices with h_size_C | h_size_D
  · exact exists_gadget_of_component hBal h_min S p q hpq_ne hS_eq hp_S hq_S
      C hC_sub h_sealed_C u1 hu1_in_C u2 hu2_Sc hu2_notin_C
      (by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card])
      (port_degree_ne_three_gen C hC_sub h_sealed_C u2 hu2_Sc hu2_notin_C)
      (port_has_neighbor_gen C hC_sub h_sealed_C u1 hu1_in_C hu1_Sc)

  · exact exists_gadget_of_component hBal h_min S p q hpq_ne hS_eq hp_S hq_S
      D hD_sub h_sealed_D u2 hu2_in_D u1 hu1_Sc hu1_notin_D
      (by rwa [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card])
      (port_degree_ne_three_gen D hD_sub h_sealed_D u1 hu1_Sc hu1_notin_D)
      (port_has_neighbor_gen D hD_sub h_sealed_D u2 hu2_in_D hu2_Sc)

end NeedsBal
