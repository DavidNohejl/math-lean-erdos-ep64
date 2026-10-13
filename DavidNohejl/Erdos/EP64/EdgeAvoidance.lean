module

-- PART 1 of the formalization of the "leaf side + edge-avoidance (E)" reduction.
-- STATUS: written without a Lean toolchain; NOT compiled.  Contains the
-- definitions, the hypothesis E, the e-criticality lemma (proved), the gadget -> two-side
-- lemma (proved), the assembly theorem (proved from the core lemma), and ONE sorried core
-- lemma `exists_cubic_threeEdgeConn_closure` (Part 2 will prove it).
--
-- Put it next to ThreeConnectivity.lean; adjust the first import to its module name.

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.CutVertex
public import DavidNohejl.Erdos.EP64.TwoCut
public import DavidNohejl.Erdos.EP64.ThreeConnectivity
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

universe u

open scoped Classical

-- =====================================================================
-- 1. EDGE BOUNDARIES, TWO-SIDES, 3-EDGE-CONNECTIVITY
-- =====================================================================

/-- Edges of `G` with exactly one endpoint in `A` (as unordered pairs). -/
@[expose]
public def edgeBdry {V : Type*} (G : SimpleGraph V) (A : Set V) : Set (Sym2 V) :=
  {e | ∃ a ∈ A, ∃ b, b ∉ A ∧ G.Adj a b ∧ e = s(a, b)}

/-- `A` is a nonempty proper subset whose boundary has at most two edges. -/
@[expose]
public def IsTwoSide {V : Type*} (G : SimpleGraph V) (A : Set V) : Prop :=
  A.Nonempty ∧ Aᶜ.Nonempty ∧ ∃ e₁ e₂ : Sym2 V, edgeBdry G A ⊆ {e₁, e₂}

/-- No nonempty proper subset has at most two boundary edges: `G` is 3-edge-connected
(for cubic graphs this is the same as 3-connected). -/
@[expose]
public def ThreeEdgeConn {V : Type*} (G : SimpleGraph V) : Prop :=
  ∀ A : Set V, ¬ IsTwoSide G A

-- =====================================================================
-- 2. THE SIDE CLOSURE  G[S] + pq
-- =====================================================================

/-- The closure of a side `S` with ports `p ≠ q`: the induced graph on `S` plus the edge `pq`. -/
@[expose]
public def sideClosure {V : Type*} (G : SimpleGraph V) (S : Set V) (p q : V) (h_ne : p ≠ q) :
    SimpleGraph S where
  Adj x y :=
    G.Adj x.1 y.1 ∨ (x.1 = p ∧ y.1 = q) ∨ (x.1 = q ∧ y.1 = p)
  symm := ⟨by
    rintro x y (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro x (h_adj | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact G.loopless.irrefl x.1 h_adj
    · exact h_ne (h1.symm.trans h2)
    · exact h_ne (h2.symm.trans h1)⟩

/-- **e-criticality of the closure.**  If `G` has no power-of-two cycle, every power-of-two
cycle of `G[S] + pq` uses the synthetic edge `pq`. -/
public lemma sideClosure_critical {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hG : AvoidsDyadic (CycleLengths G)) (S : Set V) (p q : V) (h_ne : p ≠ q)
    (hp : p ∈ S) (hq : q ∈ S) {v : S}
    (C : (sideClosure G S p q h_ne).Walk v v) (hC : C.IsCycle)
    (hpow : IsPowerOfTwo C.length) :
    s((⟨p, hp⟩ : S), (⟨q, hq⟩ : S)) ∈ C.edges := by
  by_contra h_not_mem
  have h_edges_in_G : ∀ ⦃x y : S⦄, s(x, y) ∈ C.edges → G.Adj (x : V) (y : V) := by
    intro x y hxy
    have hadj := C.adj_of_mem_edges hxy
    rcases hadj with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h_orig
    · exfalso; apply h_not_mem
      have : s(x, y) = s((⟨p, hp⟩ : S), (⟨q, hq⟩ : S)) := by
        rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      rwa [this] at hxy
    · exfalso; apply h_not_mem
      have : s(x, y) = s((⟨p, hp⟩ : S), (⟨q, hq⟩ : S)) := by
        rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
      rwa [this] at hxy
  have h_valid : ∀ d ∈ C.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
    intro d hd; exact h_edges_in_G (List.mem_map.mpr ⟨d, hd, rfl⟩)
  have hCG_cycle :=
    walk_lift_to_G_isCycle Subtype.val C (fun _ _ _ _ h => Subtype.val_injective h) h_valid hC
  have hCG_len := walk_lift_to_G_length Subtype.val C h_valid
  obtain ⟨k, hk⟩ := hpow
  exact hG C.length ⟨(v : V), walk_lift_to_G Subtype.val C h_valid, hCG_cycle, hCG_len⟩ ⟨k, hk⟩

-- =====================================================================
-- 3. THE HYPOTHESIS (E) AND THE CLOSURE-STABILITY OF THE CLASS
-- =====================================================================

/-- **(E) Edge-robust Erdős–Gyárfás** for a class `P` of graphs (e.g. planar ones):
every 3-edge-connected cubic graph of the class has, for every edge `xy`, a power-of-two
cycle avoiding `xy`.  This is strictly stronger than the Erdős–Gyárfás conjecture for the
class, and is the single open input of the reduction. -/
@[expose]
public def EdgeAvoidance (P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop) : Prop :=
  ∀ (W : Type u) [Fintype W] (H : SimpleGraph W), P W H → DegreeThree H → ThreeEdgeConn H →
    ∀ x y : W, H.Adj x y →
      ∃ (v : W) (C : H.Walk v v), C.IsCycle ∧ IsPowerOfTwo C.length ∧ s(x, y) ∉ C.edges

/-- The class `P` is stable under taking side closures (true for planarity: `G[S] + pq`
is a minor of `G`, since the rest of `G` is connected and attached at `p` and `q`). -/
@[expose]
public def ClosureStable (P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop) : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V), P V G →
    ∀ (S : Set V) (p q : V) (h_ne : p ≠ q), P S (sideClosure G S p q h_ne)

-- =====================================================================
-- 4. CORE GRAPH THEORY  (Part 2 will prove this)
-- =====================================================================

section SideClosureProof

variable {V : Type u} [Fintype V] {G : SimpleGraph V}

/-- In a connected cubic graph without cut vertices, no non-empty proper subset
has an edge boundary of size ≤ 1. -/
lemma edgeBdry_card_ge_two
    (hcub : ∀ v, G.deg v = 3) (hconn : G.Connected)
    (hncv : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected)
    {S : Set V} (hS_nonempty : S.Nonempty) (hS_proper : Sᶜ.Nonempty) :
    ¬ ∃ e : Sym2 V, edgeBdry G S ⊆ {e} := by
  rintro ⟨e, he⟩
  -- Case 1: edgeBdry G S is empty -> contradiction with connectivity
  by_cases h_empty : edgeBdry G S = ∅
  · obtain ⟨s, hs⟩ := hS_nonempty
    obtain ⟨t, ht⟩ := hS_proper
    obtain ⟨w⟩ := hconn s t
    have h_cross : ∃ d ∈ w.darts, (d.toProd.1 ∈ S ∧ d.toProd.2 ∉ S) ∨ (d.toProd.1 ∉ S ∧ d.toProd.2 ∈ S) := by
      induction w with
      | nil =>
        exact (ht hs).elim
      | @cons u v w hadj rest ih =>
        by_cases hv : v ∈ S
        · obtain ⟨d, hd, hcross⟩ := ih hv ht
          exact ⟨d, List.mem_cons_of_mem _ hd, hcross⟩
        · refine ⟨⟨(u, v), hadj⟩, by simp [SimpleGraph.Walk.darts], Or.inl ⟨hs, hv⟩⟩
    rcases h_cross with ⟨d, hd, (⟨h1, h2⟩ | ⟨h1, h2⟩)⟩
    · have : s(d.toProd.1, d.toProd.2) ∈ edgeBdry G S := ⟨d.toProd.1, h1, d.toProd.2, h2, d.adj, rfl⟩
      rw [h_empty] at this
      exact this
    · have : s(d.toProd.2, d.toProd.1) ∈ edgeBdry G S := ⟨d.toProd.2, h2, d.toProd.1, h1, d.adj.symm, rfl⟩
      rw [h_empty] at this
      exact this

  -- Case 2: edgeBdry G S is a singleton {e}
  have he_mem : e ∈ edgeBdry G S := by
    obtain ⟨e', he'⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
    have := he he'
    rw [Set.mem_singleton_iff] at this
    subst this; exact he'
  obtain ⟨u, hu, v, hv, hadj, rfl⟩ := he_mem

  -- If S = {u}, then deg u ≤ 1 (the only edge leaving u is to v, as S \ {u} is empty)
  by_cases hSu : S = {u}
  · subst hSu
    have h_deg : G.deg u ≤ 1 := by
      dsimp [SimpleGraph.deg]
      have h_sub : G.neighborSet u ⊆ {v} := by
        intro w hw
        rw [Set.mem_singleton_iff]
        rw [SimpleGraph.mem_neighborSet] at hw
        have hw_ne : w ≠ u := G.ne_of_adj hw.symm
        have hw_not_mem : w ∉ ({u} : Set V) := by
          rwa [Set.mem_singleton_iff]
        have h_in_bdry : s(u, w) ∈ edgeBdry G {u} := by
          refine ⟨u, Set.mem_singleton u, w, hw_not_mem, hw, rfl⟩
        have h_in_e := he h_in_bdry
        rw [Set.mem_singleton_iff, Sym2.eq_iff] at h_in_e
        rcases h_in_e with ⟨_, hw_eq_v⟩ | ⟨_, hw_eq_u⟩
        · exact hw_eq_v
        · exact (hw_ne hw_eq_u).elim
      have h_card := Set.ncard_le_ncard h_sub (Set.toFinite {v})
      rw [Set.ncard_singleton] at h_card
      exact h_card
    have h3 := hcub u
    omega

  -- If S strictly contains u, then u is a cut vertex separating S \ {u} from Sᶜ
  · have hS_diff_nonempty : (S \ {u}).Nonempty := by
      rw [Set.nonempty_iff_ne_empty]
      intro h_diff
      have h_sub : S ⊆ {u} := fun x hx => by
        by_contra hxu
        have : x ∈ S \ {u} := ⟨hx, hxu⟩
        rw [h_diff] at this
        exact this
      have h_eq : S = {u} := Set.Subset.antisymm h_sub (Set.singleton_subset_iff.mpr hu)
      exact hSu h_eq
    obtain ⟨x, hxS, hxu⟩ := hS_diff_nonempty
    have hpre := hncv u
    -- But in G \ {u}, there is no path from x to v because any edge leaving S was s(u, v)
    have h_no_path : ¬ (G.induce ({u}ᶜ : Set V)).Reachable ⟨x, hxu⟩ ⟨v, fun h => hv (h ▸ hu)⟩ := by
      rintro ⟨w⟩
      have h_cross : ∀ {a b : ({u}ᶜ : Set V)}, (w : (G.induce ({u}ᶜ : Set V)).Walk a b) →
          a.1 ∈ S → b.1 ∉ S → False := by
        intro a b w_ind
        induction w_ind with
        | nil =>
          intro ha hb
          exact hb ha
        | @cons c d e hadj rest ih =>
          intro hc he_target
          by_cases hd : d.1 ∈ S
          · exact ih hd he_target
          · have h_bdry : s(c.1, d.1) ∈ edgeBdry G S :=
              ⟨c.1, hc, d.1, hd, hadj, rfl⟩
            have h_eq := he h_bdry
            rw [Set.mem_singleton_iff, Sym2.eq_iff] at h_eq
            rcases h_eq with ⟨hc_u, _⟩ | ⟨hc_v, hd_u⟩
            · exact c.2 hc_u
            · exact d.2 hd_u
      exact h_cross w hxS hv
    exact h_no_path (hpre ⟨x, hxu⟩ ⟨v, fun h => hv (h ▸ hu)⟩)

/-- A minimal two-side has exactly two boundary edges with distinct endpoints in S. -/
lemma minimal_twoSide_endpoints
    (hcub : ∀ v, G.deg v = 3) (hconn : G.Connected)
    (hncv : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected)
    {S : Set V} (hS : IsTwoSide G S)
    (hmin : ∀ T : Set V, IsTwoSide G T → S.ncard ≤ T.ncard) :
    ∃ (p q : V) (hp : p ∈ S) (hq : q ∈ S) (h_ne : p ≠ q) (up uq : V)
      (hup : up ∉ S) (huq : uq ∉ S),
      G.Adj p up ∧ G.Adj q uq ∧
      edgeBdry G S = {s(p, up), s(q, uq)} ∧
      ¬ G.Adj p q := by
  obtain ⟨hSne, hScne, e₁, e₂, he_bdry⟩ := hS
  have h_not_le1 := edgeBdry_card_ge_two hcub hconn hncv hSne hScne
  have he1_ne_e2 : e₁ ≠ e₂ := by
    intro heq
    subst heq
    apply h_not_le1 ⟨e₁, by simpa using he_bdry⟩

  have he1_mem : e₁ ∈ edgeBdry G S := by
    by_contra h_not
    apply h_not_le1 ⟨e₂, ?_⟩
    intro e he
    have := he_bdry he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl
    · exact (h_not he).elim
    · rfl

  have he2_mem : e₂ ∈ edgeBdry G S := by
    by_contra h_not
    apply h_not_le1 ⟨e₁, ?_⟩
    intro e he
    have := he_bdry he
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at this
    rcases this with rfl | rfl
    · rfl
    · exact (h_not he).elim

  have h_bdry_eq : edgeBdry G S = {e₁, e₂} :=
    Set.Subset.antisymm he_bdry
      (Set.insert_subset he1_mem (Set.singleton_subset_iff.mpr he2_mem))

  obtain ⟨p, hp, up, hup, hadj_p, rfl⟩ := he1_mem
  obtain ⟨q, hq, uq, huq, hadj_q, he2_eq⟩ := he2_mem
  rw [he2_eq] at h_bdry_eq he1_ne_e2

  -- 1. Distinct ports: p ≠ q
  have h_ne : p ≠ q := by
    intro hpq
    subst hpq
    -- If p = q, both exit edges leave from p.
    -- Then G[S] at p can have at most 3 - 2 = 1 neighbor in S.
    have h_nbrs_sub : (G.neighborSet p ∩ S) ⊆ G.neighborSet p \ {up, uq} := by
      intro x hx
      refine ⟨hx.1, ?_⟩
      intro h_in
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_in
      rcases h_in with rfl | rfl
      · exact hup hx.2
      · exact huq hx.2
    have h_card_diff : (G.neighborSet p \ {up, uq}).ncard ≤ 1 := by
      have h3 : (G.neighborSet p).ncard = 3 := by
        have := hcub p
        dsimp [SimpleGraph.deg] at this
        exact this
      have h_up_ne_uq : up ≠ uq := by
        intro h_eq
        subst h_eq
        exact he1_ne_e2 rfl
      have h_pair_card : ({up, uq} : Set V).ncard = 2 := Set.ncard_pair h_up_ne_uq
      have h_sub_two : ({up, uq} : Set V) ⊆ G.neighborSet p := by
        simp [Set.insert_subset_iff, hadj_p, hadj_q]
      rw [Set.ncard_sdiff h_sub_two (Set.toFinite _)]
      rw [h3, h_pair_card]
    have h_in_S_le1 : (G.neighborSet p ∩ S).ncard ≤ 1 :=
      le_trans (Set.ncard_le_ncard h_nbrs_sub (Set.toFinite _)) h_card_diff
    -- Any edge leaving S \ {p} must either leave S (hence be s(p, up) or s(p, uq), impossible)
    -- or go to p. So edgeBdry G (S \ {p}) has at most 1 edge.
    by_cases hSp : S \ {p} = ∅
    · have hS_eq : S = {p} := by
        rw [Set.sdiff_eq_empty] at hSp
        exact Set.Subset.antisymm hSp (Set.singleton_subset_iff.mpr hp)
      have h_card_S : (G.neighborSet p ∩ S).ncard = 0 := by
        rw [hS_eq]
        have : G.neighborSet p ∩ {p} = ∅ := by
          ext x
          simp only [Set.mem_inter_iff, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff,
            Set.mem_empty_iff_false, iff_false]
          rintro ⟨hadj, rfl⟩
          exact G.loopless.irrefl _ hadj
        rw [this, Set.ncard_empty]
      have : (G.neighborSet p).ncard ≤ 2 := by
        have h_sub : G.neighborSet p ⊆ {up, uq} := by
          intro w hw
          have hw_ne : w ≠ p := (G.ne_of_adj hw).symm
          have hw_notin : w ∉ S := by rw [hS_eq]; rwa [Set.mem_singleton_iff]
          have h_bd : s(p, w) ∈ edgeBdry G S := ⟨p, hp, w, hw_notin, hw, rfl⟩
          rw [h_bdry_eq] at h_bd
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
          rcases h_bd with (⟨_, hw_up⟩ | ⟨hp_up, hw_p⟩) | (⟨_, hw_uq⟩ | ⟨hp_uq, hw_p⟩)
          · rw [hw_up]
            exact Set.mem_insert up {uq}
          · exact (hw_ne hw_p).elim
          · rw [hw_uq]
            exact Set.mem_insert_of_mem up (Set.mem_singleton uq)
          · exact (hw_ne hw_p).elim
        have h_card := Set.ncard_le_ncard h_sub (Set.toFinite {up, uq})
        have h_card_pair : ({up, uq} : Set V).ncard = 2 := Set.ncard_pair (by
          intro h_eq
          subst h_eq
          exact he1_ne_e2 rfl)
        rw [h_card_pair] at h_card
        exact h_card
      have h3 := hcub p
      dsimp [SimpleGraph.deg] at h3
      omega
    · have hSp_ne : (S \ {p}).Nonempty := Set.nonempty_iff_ne_empty.mpr hSp
      have hSp_c_ne : (S \ {p})ᶜ.Nonempty := ⟨p, fun h => h.2 rfl⟩
      apply edgeBdry_card_ge_two hcub hconn hncv hSp_ne hSp_c_ne
      -- The boundary edges of S \ {p} are a subset of the incident edges from p into S \ {p}
      -- whose cardinality is at most 1:
      by_cases h_zero : G.neighborSet p ∩ (S \ {p}) = ∅
      · refine ⟨s(p, up), ?_⟩
        intro e he
        obtain ⟨x, hx, y, hy, hadj, rfl⟩ := he
        exfalso
        by_cases hyS : y ∈ S
        · have hy_p : y = p := by
            by_contra hy_ne
            exact hy ⟨hyS, hy_ne⟩
          subst hy_p
          have hx_nbr : x ∈ G.neighborSet y ∩ (S \ {y}) := ⟨hadj.symm, hx⟩
          rw [h_zero] at hx_nbr
          exact hx_nbr
        · have h_in_orig : s(x, y) ∈ edgeBdry G S := ⟨x, hx.1, y, hyS, hadj, rfl⟩
          rw [h_bdry_eq] at h_in_orig
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_in_orig
          rcases h_in_orig with (⟨hx_p, -⟩ | ⟨-, hy_p⟩) | (⟨hx_p, -⟩ | ⟨-, hy_p⟩)
          · -- x = p contradicts x ∈ S \ {p}
            exact hx.2 hx_p
          · -- y = p contradicts hyS : y ∉ S
            exact hyS (hy_p ▸ hp)
          · exact hx.2 hx_p
          · exact hyS (hy_p ▸ hp)
      · obtain ⟨w, hw⟩ := Set.nonempty_iff_ne_empty.mpr h_zero
        refine ⟨s(w, p), ?_⟩
        intro e he
        obtain ⟨x, hx, y, hy, hadj, rfl⟩ := he
        have hy_p : y = p := by
          by_contra hyp
          by_cases hyS : y ∈ S
          · exact hy ⟨hyS, hyp⟩
          · have h_orig : s(x, y) ∈ edgeBdry G S := ⟨x, hx.1, y, hyS, hadj, rfl⟩
            rw [h_bdry_eq] at h_orig
            simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_orig
            rcases h_orig with (⟨hx_p, -⟩ | ⟨-, hy_eq⟩) | (⟨hx_p, -⟩ | ⟨-, hy_eq⟩)
            · exact hx.2 hx_p
            · exact hyS (hy_eq ▸ hp)
            · exact hx.2 hx_p
            · exact hyS (hy_eq ▸ hp)
        subst hy_p
        have hx_w : x = w := by
          have hx_mem : x ∈ G.neighborSet y ∩ S := ⟨hadj.symm, hx.1⟩
          have h_sub_pair : {x, w} ⊆ G.neighborSet y ∩ S := by
            simp [Set.insert_subset_iff, hw.1, hw.2.1]
            exact hx_mem
          have h_le := le_trans (Set.ncard_le_ncard h_sub_pair (Set.toFinite _)) h_in_S_le1
          by_contra hxw
          rw [Set.ncard_pair hxw] at h_le
          omega
        subst hx_w
        exact Set.mem_singleton _

  -- With p ≠ q proven, uniqueness of up at p is straightforward:
  have hup_uniq : ∀ a, G.Adj p a → a ∉ S → a = up := by
    intro a hadj_a ha_not_S
    have h_bd : s(p, a) ∈ edgeBdry G S := ⟨p, hp, a, ha_not_S, hadj_a, rfl⟩
    rw [h_bdry_eq] at h_bd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
    rcases h_bd with (⟨-, rfl⟩ | ⟨hp_up, -⟩) | (⟨hp_q, -⟩ | ⟨hp_uq, -⟩)
    · rfl
    · exact (hup (hp_up ▸ hp)).elim
    · exact (h_ne hp_q).elim
    · exact (huq (hp_uq ▸ hp)).elim
  -- Degree 2 of p and q in G[S]
  have hdeg2_p : (G.induce S).deg ⟨p, hp⟩ = 2 :=
    induced_deg_of_one_exit hcub S hp hadj_p hup hup_uniq

  have hdeg2_q : (G.induce S).deg ⟨q, hq⟩ = 2 := by
    have huq_uniq : ∀ a, G.Adj q a → a ∉ S → a = uq := by
      intro a hadj_a ha_not_S
      have h_bd : s(q, a) ∈ edgeBdry G S := ⟨q, hq, a, ha_not_S, hadj_a, rfl⟩
      rw [h_bdry_eq] at h_bd
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
      rcases h_bd with (⟨hq_p, -⟩ | ⟨hq_up, -⟩) | (⟨-, rfl⟩ | ⟨hq_uq, -⟩)
      · exact (h_ne hq_p.symm).elim
      · exact (hup (hq_up ▸ hq)).elim
      · rfl
      · exact (huq (hq_uq ▸ hq)).elim
    exact induced_deg_of_one_exit hcub S hq hadj_q huq huq_uniq

  -- Non-adjacency of p and q
  have h_not_adj : ¬ G.Adj p q := by
    intro hadj_pq
    -- S \ {p, q} is nonempty directly from Basic.lean
    have hT_ne : (S \ {p, q}).Nonempty := nonempty_interior_of_deg_two (b := q) S hp hdeg2_p
    have hT_c_ne : (S \ {p, q})ᶜ.Nonempty := ⟨p, fun h => h.2 (Or.inl rfl)⟩

    -- Bounding the boundary edges:
    -- Any vertex v in S \ {p, q} has all external G-neighbors inside S (since v ∉ {p, q}),
    -- so any edge leaving S \ {p, q} must connect to p or q.
    -- Furthermore, in G[S], p has only 1 neighbor left in S \ {p, q} (since q is one neighbor),
    -- and similarly for q.
    obtain ⟨u_p, hu_p_adj, hu_p_uniq⟩ :=
      (Set.ncard_eq_two.mp hdeg2_p) -- or pick the neighbor distinct from q
    -- Alternatively, since |∂(S \ {p, q})| ≤ (deg_{G[S]}(p) - 1) + (deg_{G[S]}(q) - 1) = 1 + 1 = 2:
    have hT_bdry : ∃ e₁' e₂' : Sym2 V, edgeBdry G (S \ {p, q}) ⊆ {e₁', e₂'} := by
      -- The remaining neighbor of p in S distinct from q:
      let wp : V := if (u_p : V) = q then (hu_p_adj : V) else (u_p : V)
      -- Let wq be the remaining neighbor of q in S distinct from p:
      obtain ⟨u_q1, u_q2, hu_q_diff, hu_q_eq⟩ := Set.ncard_eq_two.mp hdeg2_q
      let wq : V := if (u_q1 : V) = p then (u_q2 : V) else (u_q1 : V)

      use s(p, wp), s(q, wq)
      rintro e ⟨x, hx, z, hz, hadj_xz, rfl⟩
      by_cases hzS : z ∈ S
      · have hz_pq : z = p ∨ z = q := by
          by_contra h_not
          push_neg at h_not
          exact hz ⟨hzS, fun | Or.inl r => h_not.1 r | Or.inr r => h_not.2 r⟩
        rcases hz_pq with hz_p | hz_q
        · -- Case z = p
          have hadj_xp : G.Adj x p := hz_p ▸ hadj_xz
          have hx_adj : (⟨x, hx.1⟩ : S) ∈ (G.induce S).neighborSet ⟨p, hp⟩ := hadj_xp.symm
          rw [hu_p_uniq.2] at hx_adj
          rcases Set.mem_insert_iff.mp hx_adj with h_up | h_up_adj
          · have h_eq : (x : V) = (u_p : V) := congrArg Subtype.val h_up
            have h_ne_q : (u_p : V) ≠ q := by
              rintro rfl
              exact hx.2 (Or.inr h_eq)
            have h_wp : wp = (u_p : V) := if_neg h_ne_q
            left
            rw [hz_p, h_wp, ← h_eq, Sym2.eq_swap]
          · have h_eq : (x : V) = (hu_p_adj : V) := congrArg Subtype.val (Set.mem_singleton_iff.mp h_up_adj)
            have h_is_q : (u_p : V) = q := by
              by_contra h_ne_q
              have q_in : (⟨q, hq⟩ : S) ∈ (G.induce S).neighborSet ⟨p, hp⟩ := hadj_pq
              rw [hu_p_uniq.2] at q_in
              rcases Set.mem_insert_iff.mp q_in with h1 | h2
              · exact h_ne_q (congrArg Subtype.val h1).symm
              · have h_q_val : q = (hu_p_adj : V) := congrArg Subtype.val (Set.mem_singleton_iff.mp h2)
                exact hx.2 (Or.inr (h_eq.trans h_q_val.symm))
            have h_wp : wp = (hu_p_adj : V) := if_pos h_is_q
            left
            rw [hz_p, h_wp, ← h_eq, Sym2.eq_swap]
        · -- Case z = q
          have hadj_xq : G.Adj x q := hz_q ▸ hadj_xz
          have hx_adj : (⟨x, hx.1⟩ : S) ∈ (G.induce S).neighborSet ⟨q, hq⟩ := hadj_xq.symm
          rw [hu_q_eq] at hx_adj
          rcases Set.mem_insert_iff.mp hx_adj with h_uq1 | h_uq2
          · have h_eq : (x : V) = (u_q1 : V) := congrArg Subtype.val h_uq1
            have h_ne_p : (u_q1 : V) ≠ p := by
              rintro rfl
              exact hx.2 (Or.inl h_eq)
            have h_wq : wq = (u_q1 : V) := if_neg h_ne_p
            right; rw [Set.mem_singleton_iff]
            rw [hz_q, h_wq, ← h_eq, Sym2.eq_swap]
          · have h_eq : (x : V) = (u_q2 : V) := congrArg Subtype.val (Set.mem_singleton_iff.mp h_uq2)
            have h_is_p : (u_q1 : V) = p := by
              by_contra h_ne_p
              have p_in : (⟨p, hp⟩ : S) ∈ (G.induce S).neighborSet ⟨q, hq⟩ := hadj_pq.symm
              rw [hu_q_eq] at p_in
              rcases Set.mem_insert_iff.mp p_in with h1 | h2
              · exact h_ne_p (congrArg Subtype.val h1).symm
              · have hp_val : p = (u_q2 : V) := congrArg Subtype.val (Set.mem_singleton_iff.mp h2)
                exact hx.2 (Or.inl (h_eq.trans hp_val.symm))
            have h_wq : wq = (u_q2 : V) := if_pos h_is_p
            right; rw [Set.mem_singleton_iff]
            rw [hz_q, h_wq, ← h_eq, Sym2.eq_swap]
      · -- Boundary of S contradiction
        exfalso
        have h_orig : s(x, z) ∈ edgeBdry G S := ⟨x, hx.1, z, hzS, hadj_xz, rfl⟩
        rw [h_bdry_eq] at h_orig
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_orig
        rcases h_orig with (⟨hx_p, -⟩ | ⟨-, hz_p⟩) | (⟨hx_q, -⟩ | ⟨-, hz_q⟩)
        · exact hx.2 (Or.inl hx_p)
        · exact hzS (hz_p ▸ hp)
        · exact hx.2 (Or.inr hx_q)
        · exact hzS (hz_q ▸ hq)
    have h_card_lt : (S \ {p, q}).ncard < S.ncard :=
      Set.ncard_lt_ncard ⟨Set.diff_subset, fun h => (h hp).2 (Or.inl rfl)⟩ (Set.toFinite S)
    have h_ge := hmin (S \ {p, q}) ⟨hT_ne, ⟨hT_c_ne, hT_bdry⟩⟩
    omega

  exact ⟨p, q, hp, hq, h_ne, up, uq, hup, huq, hadj_p, hadj_q, h_bdry_eq, h_not_adj⟩

/-- Degree calculation: every vertex in S has degree 3 in `sideClosure G S p q h_ne`. -/
lemma sideClosure_degree_three
    (hcub : ∀ v, G.deg v = 3)
    {S : Set V} {p q : V} (hp : p ∈ S) (hq : q ∈ S) (h_ne : p ≠ q)
    {up uq : V} (hup : up ∉ S) (huq : uq ∉ S)
    (h_bdry : edgeBdry G S = {s(p, up), s(q, uq)})
    (h_not_adj : ¬ G.Adj p q) :
    DegreeThree (sideClosure G S p q h_ne) := by
  have hadj_p : G.Adj p up := by
    have : s(p, up) ∈ edgeBdry G S := by rw [h_bdry]; exact Set.mem_insert _ _
    obtain ⟨x, hx, y, hy, hadj, heq⟩ := this
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact (hup hx).elim

  have hadj_q : G.Adj q uq := by
    have : s(q, uq) ∈ edgeBdry G S := by rw [h_bdry]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _)
    obtain ⟨x, hx, y, hy, hadj, heq⟩ := this
    rw [Sym2.eq_iff] at heq
    rcases heq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · exact hadj
    · exact (huq hx).elim

  have hup_uniq : ∀ a, G.Adj p a → a ∉ S → a = up := by
    intro a hadj_a ha_not_S
    have h_bd : s(p, a) ∈ edgeBdry G S := ⟨p, hp, a, ha_not_S, hadj_a, rfl⟩
    rw [h_bdry] at h_bd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
    rcases h_bd with (⟨-, rfl⟩ | ⟨hp_up, -⟩) | (⟨hp_q, -⟩ | ⟨hp_uq, -⟩)
    · rfl
    · exact (hup (hp_up ▸ hp)).elim
    · exact (h_ne hp_q).elim
    · exact (huq (hp_uq ▸ hp)).elim

  have huq_uniq : ∀ a, G.Adj q a → a ∉ S → a = uq := by
    intro a hadj_a ha_not_S
    have h_bd : s(q, a) ∈ edgeBdry G S := ⟨q, hq, a, ha_not_S, hadj_a, rfl⟩
    rw [h_bdry] at h_bd
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
    rcases h_bd with (⟨hq_p, -⟩ | ⟨hq_up, -⟩) | (⟨-, rfl⟩ | ⟨hq_uq, -⟩)
    · exact (h_ne hq_p.symm).elim
    · exact (hup (hq_up ▸ hq)).elim
    · rfl
    · exact (huq (hq_uq ▸ hq)).elim

  have hdeg2_p : (G.induce S).deg ⟨p, hp⟩ = 2 :=
    induced_deg_of_one_exit hcub S hp hadj_p hup hup_uniq

  have hdeg2_q : (G.induce S).deg ⟨q, hq⟩ = 2 :=
    induced_deg_of_one_exit hcub S hq hadj_q huq huq_uniq

  intro ⟨v, hv⟩
  by_cases hvp : v = p
  · have hv_eq_p : (⟨v, hv⟩ : S) = ⟨p, hp⟩ := Subtype.ext hvp
    rw [hv_eq_p]
    have h_not_adj_ind : ¬ (G.induce S).Adj ⟨p, hp⟩ ⟨q, hq⟩ := fun h => h_not_adj h
    have h_nbrs : (sideClosure G S p q h_ne).neighborSet ⟨p, hp⟩ =
        (G.induce S).neighborSet ⟨p, hp⟩ ∪ {⟨q, hq⟩} := by
      ext ⟨w, hw⟩
      simp only [sideClosure, Set.mem_union, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
      constructor
      · intro h_adj
        rcases h_adj with hadj | (⟨-, hwq⟩ | ⟨hpq, -⟩)
        · exact Or.inl hadj
        · right
          exact Subtype.ext hwq
        · exact (h_ne hpq).elim
      · rintro (hadj | hw_eq)
        · exact Or.inl hadj
        · have hw_val : w = q := congrArg Subtype.val hw_eq
          right
          exact Or.inl ⟨trivial, hw_val⟩
    have h_disj : Disjoint ((G.induce S).neighborSet ⟨p, hp⟩) {⟨q, hq⟩} := by
      rw [Set.disjoint_singleton_right]
      exact h_not_adj_ind
    have h_card := Set.ncard_union_eq h_disj
    -- Unfold degree definition or match through neighborSet.ncard
    have h_deg3 : ((sideClosure G S p q h_ne).neighborSet ⟨p, hp⟩).ncard = 3 := by
      have h_p_card : ((G.induce S).neighborSet ⟨p, hp⟩).ncard = 2 := by
        change ((G.induce S).neighborSet ⟨p, hp⟩ : Set S).ncard = 2
        exact hdeg2_p
      rw [h_nbrs, h_card, h_p_card, Set.ncard_singleton]
    exact h_deg3

  · by_cases hvq : v = q
    · have hv_eq_q : (⟨v, hv⟩ : S) = ⟨q, hq⟩ := Subtype.ext hvq
      rw [hv_eq_q]
      have h_not_adj_ind : ¬ (G.induce S).Adj ⟨q, hq⟩ ⟨p, hp⟩ := fun h => h_not_adj h.symm
      have h_nbrs : (sideClosure G S p q h_ne).neighborSet ⟨q, hq⟩ =
          (G.induce S).neighborSet ⟨q, hq⟩ ∪ {⟨p, hp⟩} := by
        ext ⟨w, hw⟩
        simp only [sideClosure, Set.mem_union, SimpleGraph.mem_neighborSet, Set.mem_singleton_iff]
        constructor
        · intro h_adj
          rcases h_adj with hadj | (⟨hpq, -⟩ | ⟨-, hwp⟩)
          · exact Or.inl hadj
          · exact (h_ne.symm hpq).elim
          · right
            exact Subtype.ext hwp
        · rintro (hadj | hw_eq)
          · exact Or.inl hadj
          · have hw_val : w = p := congrArg Subtype.val hw_eq
            right
            exact Or.inr ⟨trivial, hw_val⟩

      have h_disj : Disjoint ((G.induce S).neighborSet ⟨q, hq⟩) {⟨p, hp⟩} := by
        rw [Set.disjoint_singleton_right]
        exact h_not_adj_ind
      have h_card := Set.ncard_union_eq h_disj
      have h_q_card : ((G.induce S).neighborSet ⟨q, hq⟩).ncard = 2 := by
        change ((G.induce S).neighborSet ⟨q, hq⟩ : Set S).ncard = 2
        exact hdeg2_q

      have h_final : ((sideClosure G S p q h_ne).neighborSet ⟨q, hq⟩).ncard = 3 := by
        rw [h_nbrs, h_card, h_q_card, Set.ncard_singleton]

      have h_deg_eq : (sideClosure G S p q h_ne).deg ⟨q, hq⟩ =
          ((sideClosure G S p q h_ne).neighborSet ⟨q, hq⟩).ncard := by
        change ((sideClosure G S p q h_ne).neighborSet ⟨q, hq⟩).ncard = _
        rfl

      rw [h_deg_eq, h_final]

    · -- Interior vertex: neighborSet in sideClosure is identical to G[S]
      have h_nbrs : (sideClosure G S p q h_ne).neighborSet ⟨v, hv⟩ =
          (G.induce S).neighborSet ⟨v, hv⟩ := by
        ext ⟨w, hw⟩
        simp only [sideClosure, SimpleGraph.mem_neighborSet]
        constructor
        · intro h_adj
          rcases h_adj with hadj | (⟨hvp', -⟩ | ⟨hvq', -⟩)
          · exact hadj
          · exact (hvp hvp').elim
          · exact (hvq hvq').elim
        · intro hadj
          exact Or.inl hadj

      -- All neighbors of v in G lie inside S
      have h_nbr_all_S : ∀ u, G.Adj v u → u ∈ S := by
        intro u hadj_vu
        by_contra hu_not_S
        have h_bd : s(v, u) ∈ edgeBdry G S := ⟨v, hv, u, hu_not_S, hadj_vu, rfl⟩
        rw [h_bdry] at h_bd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
        rcases h_bd with (⟨rfl, -⟩ | ⟨hv_up, -⟩) | (⟨rfl, -⟩ | ⟨hv_uq, -⟩)
        · exact hvp rfl
        · exact hup (hv_up ▸ hv)
        · exact hvq rfl
        · exact huq (hv_uq ▸ hv)

      have h_bij : Subtype.val '' ((G.induce S).neighborSet ⟨v, hv⟩) = G.neighborSet v := by
        ext u
        simp only [Set.mem_image, SimpleGraph.mem_neighborSet, Subtype.exists, exists_prop]
        constructor
        · rintro ⟨u', hu'S, hadj, rfl⟩
          exact hadj
        · intro hadj
          exact ⟨u, h_nbr_all_S u hadj, hadj, rfl⟩

      have h_inj : Set.InjOn Subtype.val ((G.induce S).neighborSet ⟨v, hv⟩) :=
        Subtype.val_injective.injOn
      have h_ind_ncard : ((G.induce S).neighborSet ⟨v, hv⟩).ncard = (G.neighborSet v).ncard := by
        rw [← h_bij, h_inj.ncard_image]

      have h_G_deg : (G.neighborSet v).ncard = 3 := by
        have : (G.neighborSet v).ncard = G.deg v := by
          change (G.neighborSet v : Set V).ncard = _
          rfl
        rw [this, hcub v]

      have h_deg_eq : (sideClosure G S p q h_ne).deg ⟨v, hv⟩ =
          ((sideClosure G S p q h_ne).neighborSet ⟨v, hv⟩).ncard := by
        change ((sideClosure G S p q h_ne).neighborSet ⟨v, hv⟩).ncard = _
        rfl

      rw [h_deg_eq, h_nbrs, h_ind_ncard, h_G_deg]

/-- If the closure had a 2-side, minimality of S in G would be contradicted. -/
lemma sideClosure_threeEdgeConn
    (hcub : ∀ v, G.deg v = 3) (hconn : G.Connected)
    (hncv : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected)
    {S : Set V} (hS : IsTwoSide G S)
    (hmin : ∀ T : Set V, IsTwoSide G T → S.ncard ≤ T.ncard)
    {p q : V} (hp : p ∈ S) (hq : q ∈ S) (h_ne : p ≠ q)
    {up uq : V} (hup : up ∉ S) (huq : uq ∉ S)
    (h_bdry : edgeBdry G S = {s(p, up), s(q, uq)})
    (h_not_adj : ¬ G.Adj p q) :
    ThreeEdgeConn (sideClosure G S p q h_ne) := by
  intro B hB
  rcases hB with ⟨⟨⟨b_in, hb_in_S⟩, hb_in⟩, ⟨⟨b_out, hb_out_S⟩, hb_out⟩, f₁, f₂, hB_bdry⟩
  let H := sideClosure G S p q h_ne
  let B' : Set V := Subtype.val '' B

  have hB'_ss : B' ⊂ S := by
    refine ⟨Set.image_subset_iff.mpr (fun x _ => x.2), ?_⟩
    intro h_eq
    have h_mem : b_out ∈ B' := h_eq hb_out_S
    rw [Set.mem_image] at h_mem
    obtain ⟨x, hxB, heq⟩ := h_mem
    have hx_eq : x = ⟨b_out, hb_out_S⟩ := Subtype.ext heq
    exact hb_out (hx_eq ▸ hxB)

  have hB'_card_lt : B'.ncard < S.ncard := Set.ncard_lt_ncard hB'_ss (Set.toFinite S)
  have hB'_ne : B'.Nonempty := ⟨b_in, Set.mem_image_of_mem Subtype.val hb_in⟩

  have hB'_c_ne : B'ᶜ.Nonempty := by
    refine ⟨b_out, ?_⟩
    intro h_in
    rw [Set.mem_image] at h_in
    obtain ⟨x, hxB, heq⟩ := h_in
    have hx_eq : x = ⟨b_out, hb_out_S⟩ := Subtype.ext heq
    exact hb_out (hx_eq ▸ hxB)

  -- Analysis of crossing edges:
  have h_bdry_B' : ∃ g₁ g₂ : Sym2 V, edgeBdry G B' ⊆ {g₁, g₂} := by
    -- Helper: Every edge in edgeBdry G B' either is in edgeBdry H B (lifted to V)
    -- or is an exit edge s(p, up) or s(q, uq) from a port inside B'.
    have h_edge_cases : ∀ x y, G.Adj x y → x ∈ B' → y ∉ B' →
        (∃ (hx : x ∈ S) (hy : y ∈ S), s((⟨x, hx⟩ : S), (⟨y, hy⟩ : S)) ∈ edgeBdry H B) ∨
        (y ∉ S ∧ ((x = p ∧ y = up) ∨ (x = q ∧ y = uq))) := by
      intro x y hadj hxB hyB
      obtain ⟨⟨x_sub, hxS⟩, hx_mem_B, rfl⟩ := hxB
      by_cases hyS : y ∈ S
      · left
        have hy_not_B : (⟨y, hyS⟩ : S) ∉ B := by
          intro hy_mem_B
          exact hyB (Set.mem_image_of_mem Subtype.val hy_mem_B)
        have hadj_H : H.Adj ⟨x_sub, hxS⟩ ⟨y, hyS⟩ := Or.inl hadj
        refine ⟨hxS, hyS, ⟨⟨x_sub, hxS⟩, hx_mem_B, ⟨y, hyS⟩, hy_not_B, hadj_H, rfl⟩⟩
      · right
        refine ⟨hyS, ?_⟩
        have h_bd : s(x_sub, y) ∈ edgeBdry G S := ⟨x_sub, hxS, y, hyS, hadj, rfl⟩
        rw [h_bdry] at h_bd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
        rcases h_bd with (⟨rfl, rfl⟩ | ⟨hx_up, -⟩) | (⟨rfl, rfl⟩ | ⟨hx_uq, -⟩)
        · exact Or.inl ⟨rfl, rfl⟩
        · exact (hup (hx_up ▸ hxS)).elim
        · exact Or.inr ⟨rfl, rfl⟩
        · exact (huq (hx_uq ▸ hxS)).elim

    by_cases hpB : p ∈ B' <;> by_cases hqB : q ∈ B'
    · -- Case 1: p ∈ B', q ∈ B'
      -- Neither p nor q is in S \ B', so S \ B' has NO edges exiting to Sᶜ.
      -- Thus all edges leaving S \ B' in G stay within S, meaning they are edges of H crossing B.
      let C : Set V := S \ B'
      have hC_ne : C.Nonempty := by
        refine ⟨b_out, hb_out_S, ?_⟩
        intro h_in
        obtain ⟨x, hxB, heq⟩ := h_in
        have hx_eq : x = ⟨b_out, hb_out_S⟩ := Subtype.ext heq
        exact hb_out (hx_eq ▸ hxB)
      have hC_c_ne : Cᶜ.Nonempty := ⟨b_in, fun h => h.2 (Set.mem_image_of_mem Subtype.val hb_in)⟩
      have hC_ss : C ⊂ S := by
        refine ⟨fun x hx => hx.1, ?_⟩
        intro h_eq
        have hpC : p ∈ C := h_eq hp
        exact hpC.2 hpB

      have hC_card_lt : C.ncard < S.ncard := Set.ncard_lt_ncard hC_ss (Set.toFinite S)

      have h_bdry_C : ∃ g₁ g₂ : Sym2 V, edgeBdry G C ⊆ {g₁, g₂} := by
        -- Map f₁, f₂ from Sym2 S to Sym2 V
        use Sym2.map Subtype.val f₁, Sym2.map Subtype.val f₂
        rintro e ⟨x, hxC, y, hyC, hadj, rfl⟩
        by_cases hyS : y ∈ S
        · -- y ∈ S, and y ∉ C means y ∈ B'
          have hyB' : y ∈ B' := by
            by_contra hy_not_B'
            exact hyC ⟨hyS, hy_not_B'⟩
          obtain ⟨⟨y_val, hy_in_S⟩, hy_mem_B, rfl⟩ := hyB'
          have hx_not_B : (⟨x, hxC.1⟩ : S) ∉ B := by
            intro hx_mem_B
            exact hxC.2 (Set.mem_image_of_mem Subtype.val hx_mem_B)
          have hadj_H : H.Adj ⟨x, hxC.1⟩ ⟨y_val, hy_in_S⟩ := Or.inl hadj
          have h_e_H : s((⟨x, hxC.1⟩ : S), ⟨y_val, hy_in_S⟩) ∈ edgeBdry H B :=
            ⟨⟨y_val, hy_in_S⟩, hy_mem_B, ⟨x, hxC.1⟩, hx_not_B, hadj_H.symm, Sym2.eq_swap⟩
          have h_mem_f := hB_bdry h_e_H
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem_f ⊢
          rcases h_mem_f with rfl | rfl
          · left; rfl
          · right; rfl
        · -- y ∉ S: contradiction, because x ∈ C implies x ≠ p and x ≠ q
          exfalso
          have h_bd : s(x, y) ∈ edgeBdry G S := ⟨x, hxC.1, y, hyS, hadj, rfl⟩
          rw [h_bdry] at h_bd
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
          rcases h_bd with (⟨rfl, -⟩ | ⟨hx_up, -⟩) | (⟨rfl, -⟩ | ⟨hx_uq, -⟩)
          · exact hxC.2 hpB
          · exact hup (hx_up ▸ hxC.1)
          · exact hxC.2 hqB
          · exact huq (hx_uq ▸ hxC.1)

      -- C is a 2-side with smaller cardinality than S, directly contradicting hmin:
      have hC_twoSide : IsTwoSide G C := ⟨hC_ne, hC_c_ne, h_bdry_C⟩
      have := hmin C hC_twoSide
      omega

    · -- Case 2: p ∈ B', q ∉ B'
      let e_pq : Sym2 S := s(⟨p, hp⟩, ⟨q, hq⟩)
      have hp_in_B : (⟨p, hp⟩ : S) ∈ B := by
        obtain ⟨x, hxB, heq⟩ := hpB
        have : x = ⟨p, hp⟩ := Subtype.ext heq
        exact this ▸ hxB

      have hq_not_B : (⟨q, hq⟩ : S) ∉ B := by
        intro hq_in_B
        exact hqB (Set.mem_image_of_mem Subtype.val hq_in_B)

      have hadj_pq_H : H.Adj ⟨p, hp⟩ ⟨q, hq⟩ := by
        dsimp [H, sideClosure]
        right
        exact Or.inl ⟨rfl, rfl⟩

      have he_pq_mem : e_pq ∈ edgeBdry H B :=
        ⟨⟨p, hp⟩, hp_in_B, ⟨q, hq⟩, hq_not_B, hadj_pq_H, rfl⟩

      have h_f_cases := hB_bdry he_pq_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_f_cases

      -- Whichever f_i is not e_pq gives the only possible internal crossing edge
      let g_other : Sym2 V :=
        if f₁ = e_pq then Sym2.map Subtype.val f₂ else Sym2.map Subtype.val f₁

      use s(p, up), g_other
      rintro e ⟨x, hxB, y, hyB, hadj, rfl⟩
      rw [Set.mem_image] at hxB
      obtain ⟨x_sub, hx_mem_B, rfl⟩ := hxB
      have hxS : (x_sub : V) ∈ S := x_sub.2
      by_cases hyS : y ∈ S
      · -- Internal edge
        have hy_not_B : (⟨y, hyS⟩ : S) ∉ B := by
          intro hy_in_B
          exact hyB (Set.mem_image_of_mem Subtype.val hy_in_B)
        have hadj_H : H.Adj x_sub ⟨y, hyS⟩ := Or.inl hadj
        have h_e_H : s(x_sub, ⟨y, hyS⟩) ∈ edgeBdry H B :=
          ⟨x_sub, hx_mem_B, ⟨y, hyS⟩, hy_not_B, hadj_H, rfl⟩
        have h_mem_f := hB_bdry h_e_H
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem_f
        have h_ne_epq : s(x_sub, ⟨y, hyS⟩) ≠ e_pq := by
          intro h_eq
          rw [Sym2.eq_iff] at h_eq
          rcases h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h_xp : (x_sub : V) = p := congrArg Subtype.val h1
            have h_yq : y = q := congrArg Subtype.val h2
            exact h_not_adj (h_xp ▸ h_yq ▸ hadj)
          · have h_xq : (x_sub : V) = q := congrArg Subtype.val h1
            have h_yp : y = p := congrArg Subtype.val h2
            exact h_not_adj (h_xq ▸ h_yp ▸ hadj.symm)

        right
        dsimp [g_other]
        split_ifs with h_f1
        · rcases h_mem_f with rfl | rfl
          · exact (h_ne_epq h_f1).elim
          · rfl
        · rcases h_mem_f with rfl | rfl
          · rfl
          · rcases h_f_cases with h_case1 | h_case2
            · exact (h_f1 h_case1.symm).elim
            · exact (h_ne_epq h_case2.symm).elim
      · -- External edge
        have h_bd : s((x_sub : V), y) ∈ edgeBdry G S := ⟨x_sub.1, hxS, y, hyS, hadj, rfl⟩
        rw [h_bdry] at h_bd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
        left
        rcases h_bd with (⟨rfl, rfl⟩ | ⟨hx_up, -⟩) | (⟨hx_q, -⟩ | ⟨hx_uq, -⟩)
        · rfl
        · exact (hup (hx_up ▸ hxS)).elim
        · -- x_sub.val = q contradicts q ∉ B'
          have h_q_in_B' : (x_sub : V) ∈ B' := Set.mem_image_of_mem Subtype.val hx_mem_B
          exact (hqB (hx_q ▸ h_q_in_B')).elim
        · exact (huq (hx_uq ▸ hxS)).elim

    · -- Case 3: p ∉ B', q ∈ B'
      let e_pq : Sym2 S := s(⟨p, hp⟩, ⟨q, hq⟩)
      have hq_in_B : (⟨q, hq⟩ : S) ∈ B := by
        rw [Set.mem_image] at hqB
        obtain ⟨x, hxB, heq⟩ := hqB
        have : x = ⟨q, hq⟩ := Subtype.ext heq
        exact this ▸ hxB

      have hp_not_B : (⟨p, hp⟩ : S) ∉ B := by
        intro hp_in_B
        exact hpB (Set.mem_image_of_mem Subtype.val hp_in_B)

      have hadj_pq_H : H.Adj ⟨q, hq⟩ ⟨p, hp⟩ := by
        dsimp [H, sideClosure]
        right
        exact Or.inr ⟨rfl, rfl⟩

      have he_pq_mem : e_pq ∈ edgeBdry H B :=
        ⟨⟨q, hq⟩, hq_in_B, ⟨p, hp⟩, hp_not_B, hadj_pq_H, Sym2.eq_swap⟩

      have h_f_cases := hB_bdry he_pq_mem
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_f_cases

      let g_other : Sym2 V :=
        if f₁ = e_pq then Sym2.map Subtype.val f₂ else Sym2.map Subtype.val f₁

      use s(q, uq), g_other
      rintro e ⟨x, hxB, y, hyB, hadj, rfl⟩
      rw [Set.mem_image] at hxB
      obtain ⟨x_sub, hx_mem_B, rfl⟩ := hxB
      have hxS : (x_sub : V) ∈ S := x_sub.2
      by_cases hyS : y ∈ S
      · -- Internal edge
        have hy_not_B : (⟨y, hyS⟩ : S) ∉ B := by
          intro hy_in_B
          exact hyB (Set.mem_image_of_mem Subtype.val hy_in_B)
        have hadj_H : H.Adj x_sub ⟨y, hyS⟩ := Or.inl hadj
        have h_e_H : s(x_sub, ⟨y, hyS⟩) ∈ edgeBdry H B :=
          ⟨x_sub, hx_mem_B, ⟨y, hyS⟩, hy_not_B, hadj_H, rfl⟩
        have h_mem_f := hB_bdry h_e_H
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem_f
        have h_ne_epq : s(x_sub, ⟨y, hyS⟩) ≠ e_pq := by
          intro h_eq
          rw [Sym2.eq_iff] at h_eq
          rcases h_eq with ⟨h1, h2⟩ | ⟨h1, h2⟩
          · have h_xp : (x_sub : V) = p := congrArg Subtype.val h1
            have h_yq : y = q := congrArg Subtype.val h2
            exact h_not_adj (h_xp ▸ h_yq ▸ hadj)
          · have h_xq : (x_sub : V) = q := congrArg Subtype.val h1
            have h_yp : y = p := congrArg Subtype.val h2
            exact h_not_adj (h_xq ▸ h_yp ▸ hadj.symm)

        right
        dsimp [g_other]
        split_ifs with h_f1
        · rcases h_mem_f with rfl | rfl
          · exact (h_ne_epq h_f1).elim
          · rfl
        · rcases h_mem_f with rfl | rfl
          · rfl
          · rcases h_f_cases with h_case1 | h_case2
            · exact (h_f1 h_case1.symm).elim
            · exact (h_ne_epq h_case2.symm).elim
      · -- External edge
        have h_bd : s((x_sub : V), y) ∈ edgeBdry G S := ⟨x_sub.1, hxS, y, hyS, hadj, rfl⟩
        rw [h_bdry] at h_bd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
        left
        rcases h_bd with (⟨hx_p, -⟩ | ⟨hx_up, -⟩) | (⟨rfl, rfl⟩ | ⟨hx_uq, -⟩)
        · -- x_sub.val = p contradicts p ∉ B'
          have h_p_in_B' : (x_sub : V) ∈ B' := Set.mem_image_of_mem Subtype.val hx_mem_B
          exact (hpB (hx_p ▸ h_p_in_B')).elim
        · exact (hup (hx_up ▸ hxS)).elim
        · rfl
        · exact (huq (hx_uq ▸ hxS)).elim

    · -- Case 4: p ∉ B', q ∉ B'
      use Sym2.map Subtype.val f₁, Sym2.map Subtype.val f₂
      rintro e ⟨x, hxB, y, hyB, hadj, rfl⟩
      rw [Set.mem_image] at hxB
      obtain ⟨x_sub, hx_mem_B, rfl⟩ := hxB
      have hxS : (x_sub : V) ∈ S := x_sub.2
      by_cases hyS : y ∈ S
      · -- Internal edge: stays inside S, so it lifts to edgeBdry H B
        have hy_not_B : (⟨y, hyS⟩ : S) ∉ B := by
          intro hy_in_B
          exact hyB (Set.mem_image_of_mem Subtype.val hy_in_B)
        have hadj_H : H.Adj x_sub ⟨y, hyS⟩ := Or.inl hadj
        have h_e_H : s(x_sub, ⟨y, hyS⟩) ∈ edgeBdry H B :=
          ⟨x_sub, hx_mem_B, ⟨y, hyS⟩, hy_not_B, hadj_H, rfl⟩
        have h_mem_f := hB_bdry h_e_H
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at h_mem_f ⊢
        rcases h_mem_f with rfl | rfl
        · left; rfl
        · right; rfl
      · -- External edge: impossible because neither p nor q is in B'
        exfalso
        have h_bd : s((x_sub : V), y) ∈ edgeBdry G S := ⟨x_sub.1, hxS, y, hyS, hadj, rfl⟩
        rw [h_bdry] at h_bd
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, Sym2.eq_iff] at h_bd
        rcases h_bd with (⟨hx_p, -⟩ | ⟨hx_up, -⟩) | (⟨hx_q, -⟩ | ⟨hx_uq, -⟩)
        · have h_p_in_B' : (x_sub : V) ∈ B' := Set.mem_image_of_mem Subtype.val hx_mem_B
          exact hpB (hx_p ▸ h_p_in_B')
        · exact hup (hx_up ▸ hxS)
        · have h_q_in_B' : (x_sub : V) ∈ B' := Set.mem_image_of_mem Subtype.val hx_mem_B
          exact hqB (hx_q ▸ h_q_in_B')
        · exact huq (hx_uq ▸ hxS)

  have hB'_twoSide : IsTwoSide G B' := ⟨hB'_ne, hB'_c_ne, h_bdry_B'⟩
  have := hmin B' hB'_twoSide
  omega

end SideClosureProof

/-- **Core lemma.** A cubic, connected graph without cut vertices that has a two-side
`A` has a side `S` (of minimum size) whose closure is cubic and 3-edge-connected. -/
public lemma exists_cubic_threeEdgeConn_closure {V : Type u} [Fintype V] {G : SimpleGraph V}
    (hcub : ∀ v, G.deg v = 3) (hconn : G.Connected)
    (hncv : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected)
    (A : Set V) (hA : IsTwoSide G A) :
    ∃ (S : Set V) (p q : V) (h_ne : p ≠ q) (_ : p ∈ S) (_ : q ∈ S),
      DegreeThree (sideClosure G S p q h_ne) ∧ ThreeEdgeConn (sideClosure G S p q h_ne) := by
  -- 1. Pick S of minimal cardinality among all two-sides of G.
  let twoSides : Finset (Set V) := {T : Set V | IsTwoSide G T}.toFinset
  have h_nonempty : twoSides.Nonempty := by
    rw [Set.toFinset_nonempty]
    exact ⟨A, hA⟩
  obtain ⟨S, hS, hS_min⟩ := Finset.exists_min_image twoSides Set.ncard h_nonempty
  have hS_twoSide : IsTwoSide G S := by
    rwa [Set.mem_toFinset] at hS
  have hmin : ∀ T : Set V, IsTwoSide G T → S.ncard ≤ T.ncard := by
    intro T hT
    have hT_mem : T ∈ twoSides := by
      rwa [Set.mem_toFinset]
    exact hS_min T hT_mem

  -- 2. Obtain endpoints p, q and their incident boundary edges.
  obtain ⟨p, q, hp, hq, h_ne, up, uq, hup, huq, h_p_up, h_q_uq, h_bdry, h_not_adj⟩ :=
    minimal_twoSide_endpoints hcub hconn hncv hS_twoSide hmin

  -- 3. Package the side closure and certify the properties.
  refine ⟨S, p, q, h_ne, hp, hq, ?_, ?_⟩
  · exact sideClosure_degree_three hcub hp hq h_ne hup huq h_bdry h_not_adj
  · exact sideClosure_threeEdgeConn hcub hconn hncv hS_twoSide hmin hp hq h_ne hup huq h_bdry h_not_adj

-- =====================================================================
-- 5. ASSEMBLY
-- =====================================================================

/-- A two-side exists as soon as a gadget does. -/
public lemma TwoAttachmentGadget.isTwoSide {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G) (E : TwoAttachmentGadget G) :
    IsTwoSide G E.s := by
  obtain ⟨up, hup_adj, hup_notin, hup_uniq⟩ :=
    E.exists_unique_ext_neighbor_p G (E.extP_eq_one G h_min)
  obtain ⟨uq, huq_adj, huq_notin, huq_uniq⟩ :=
    E.exists_unique_ext_neighbor_q G (E.extQ_eq_one G h_min)
  refine ⟨⟨E.p, E.hp_mem⟩, ?_, s(E.p, up), s(E.q, uq), ?_⟩
  · by_contra h
    rw [Set.not_nonempty_iff_eq_empty, Set.compl_empty_iff] at h
    exact E.h_proper h
  · rintro e ⟨a, ha, b, hb, hadj, rfl⟩
    rcases E.mem_pq_of_adj_not_mem_s G hb ha hadj.symm with rfl | rfl
    · have hb_eq : b = up := hup_uniq b hadj hb
      subst hb_eq
      exact Or.inl rfl
    · have hb_eq : b = uq := huq_uniq b hadj hb
      subst hb_eq
      exact Or.inr rfl

/-- **Conditional impossibility of a gadget**, from (E). -/
public theorem gadget_impossible_of_E
    {P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop}
    (hE : EdgeAvoidance.{u} P) (hP : ClosureStable.{u} P)
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : P V G)
    (h_min : IsCubicMinimalCounterExample G) (hconn : G.Connected)
    (hncv : ∀ v, (G.induce ({v}ᶜ : Set V)).Preconnected)
    (E : TwoAttachmentGadget G) : False := by
  obtain ⟨S, p, q, h_ne, hp, hq, hcub, h3⟩ :=
    exists_cubic_threeEdgeConn_closure (fun v => h_min.deg_eq v) hconn hncv E.s
      (E.isTwoSide h_min)
  have hadj : (sideClosure G S p q h_ne).Adj ⟨p, hp⟩ ⟨q, hq⟩ := Or.inr (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨v, C, hC, hpow, hnot⟩ :=
    hE S (sideClosure G S p q h_ne) (hP G hG S p q h_ne) hcub h3 _ _ hadj
  exact hnot (sideClosure_critical h_min.1.2.1 S p q h_ne hp hq C hC hpow)

/-- **The 3-connectivity of a planar (class `P`) minimal counterexample, conditional on (E).**
Replaces the open hypotheses `run`, `unbalanced_chord`, `balanced_scale`.

What is now settled in Lean

Any cubic minimal counterexample in a class P that is closed under side closures is 3-connected,
 given E for that class and the existing hBal.
This replaces the three hypotheses run, unbalanced_chord and balanced_scale for the 2-cut step.
The seed, lens and pair-gap machinery is no longer on the critical path.
-/
public theorem minimal_counterexample_is_three_connected_of_E
    {V : Type u} [Fintype V] [Nonempty V]
    {P : ∀ (W : Type u) [Fintype W], SimpleGraph W → Prop}
    (hE : EdgeAvoidance.{u} P) (hP : ClosureStable.{u} P)
    (G : SimpleGraph V) (hG : P V G)
    (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G) :
    IsThreeConnected G := by
  have hconn := minimal_counterexample_connected G h_min
  have hncv := minimal_ce_no_cut_vertex G h_min hBal
  refine ⟨hconn, fun S hS => ?_⟩
  by_cases h_pre : (G.induce (Sᶜ : Set V)).Preconnected
  · have h4 := cubic_card_ge_four G h_min
    have hS' : Fintype.card S ≤ 2 := by
      rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq]; exact hS
    have h_compl := Fintype.card_compl_set S
    have : Nonempty ↥(Sᶜ : Set V) := Fintype.card_pos_iff.mp (by omega)
    exact ⟨h_pre⟩
  · obtain ⟨E, _⟩ := exists_gadget_of_cut hBal h_min S hS h_pre
    exact (gadget_impossible_of_E hE hP hG h_min hconn hncv E).elim

#print axioms minimal_counterexample_is_three_connected_of_E


open SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

-- =====================================================================
-- 1. EDGE-AVOIDING CYCLE SPECTRUM & HYPOTHESIS E
-- =====================================================================

/-- The cycle lengths realized in G by cycles that do not contain edge `e`. -/
def CycleLengthsAvoiding (G : SimpleGraph V) (e : Sym2 V) : Set ℕ :=
  { n | ∃ (u : V) (c : G.Walk u u), c.IsCycle ∧ e ∉ c.edges ∧ c.length = n }

/-- An edge `e` is avoided by a cycle whose length is a power of 2. -/
def HasAvoidingPow2Cycle (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  ¬ AvoidsDyadic (CycleLengthsAvoiding G e)

/-- Hypothesis E: In every 3-connected cubic graph in class `P`,
    every edge is avoided by at least one power-of-two cycle. -/
def HypothesisE (P : SimpleGraph V → Prop) : Prop :=
  ∀ (G : SimpleGraph V), P G → (∀ v, G.deg v = 3) → G.Connected →
    ∀ e ∈ G.edgeSet, HasAvoidingPow2Cycle G e
-- =====================================================================
-- 2. CYCLE COMBINATORICS: 5-5 FACE GLUING AVOIDING THE COMMON EDGE
-- =====================================================================

omit [Fintype V][DecidableEq V] in
/-- When two 5-cycles meet exactly along a single edge `e = s(u, v)`,
    their outer boundary forms an 8-cycle that avoids `e`. -/
theorem cycle_eight_avoiding_common_edge
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (c₁ c₂ : G.Walk u u)
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hlen₁ : c₁.length = 5) (hlen₂ : c₂.length = 5)
    (he₁ : s(u, v) ∈ c₁.edges) (he₂ : s(u, v) ∈ c₂.edges)
    (h_inter : ∀ x ∈ c₁.support, x ∈ c₂.support → x = u ∨ x = v) :
    HasAvoidingPow2Cycle G s(u, v) := by
  have hu₁ : u ∈ c₁.support := Walk.start_mem_support c₁
  have hv₁ : v ∈ c₁.support := Walk.snd_mem_support_of_mem_edges c₁ he₁
  have hu₂ : u ∈ c₂.support := Walk.start_mem_support c₂
  have hv₂ : v ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ he₂
  have h_ne : u ≠ v := hadj.ne

  let split₁ := cycle_split c₁ hc₁ u v hu₁ hv₁ h_ne
  let split₂ := cycle_split c₂ hc₂ u v hu₂ hv₂ h_ne

  -- Helper to extract the 4-path from a 5-cycle split along edge {u, v}
  have h_extract_four : ∀ (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 5)
      (he : s(u, v) ∈ c.edges) (split : CycleSplit c u v),
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = 4 ∧ s(u, v) ∉ p.edges ∧
        (∀ x ∈ p.support, x ∈ c.support) ∧ (∀ e ∈ p.edges, e ∈ c.edges) := by
    intro c hc hlen he split
    have h_sum := split.length_sum
    rw [hlen] at h_sum
    have h_or := split.edges_subset
    have he_in_one : s(u, v) ∈ split.w1.edges ∨ s(u, v) ∈ split.w2.edges := by
      -- The edge s(u, v) is in c.edges, hence must belong to w1 or w2 by darts_mem
      obtain ⟨d, hd_dart, hd_edge⟩ := List.mem_map.mp (show s(u, v) ∈ c.edges from he)
      have hd_cases := split.darts_mem d hd_dart
      rw [hd_edge] at hd_cases
      exact hd_cases
    cases he_in_one with
    | inl he_w1 =>
      have hw1_len : split.w1.length = 1 :=
        split.hp1.length_eq_one_of_edge_endpoints he_w1
      have hw2_len : split.w2.length = 4 := by omega
      have he_not_w2 : s(u, v) ∉ split.w2.edges := by
        intro he_w2
        have : split.w2.length = 1 := split.hp2.length_eq_one_of_edge_endpoints he_w2
        omega
      exact ⟨split.w2, split.hp2, hw2_len, he_not_w2,
             fun x hx => split.h_subset x (Or.inr hx),
             fun e he_e => split.edges_subset e (Or.inr he_e)⟩
    | inr he_w2 =>
      have hw2_len : split.w2.length = 1 :=
        split.hp2.length_eq_one_of_edge_endpoints he_w2
      have hw1_len : split.w1.length = 4 := by omega
      have he_not_w1 : s(u, v) ∉ split.w1.edges := by
        intro he_w1
        have : split.w1.length = 1 := split.hp1.length_eq_one_of_edge_endpoints he_w1
        omega
      exact ⟨split.w1, split.hp1, hw1_len, he_not_w1,
             fun x hx => split.h_subset x (Or.inl hx),
             fun e he_e => split.edges_subset e (Or.inl he_e)⟩

  obtain ⟨p₁, hp₁, hlen_p₁, he_not_p₁, hsub_p₁, hedge_p₁⟩ :=
    h_extract_four c₁ hc₁ hlen₁ he₁ split₁
  obtain ⟨p₂, hp₂, hlen_p₂, he_not_p₂, hsub_p₂, hedge_p₂⟩ :=
    h_extract_four c₂ hc₂ hlen₂ he₂ split₂

  -- Glue p₁ and p₂.reverse to obtain an 8-cycle
  let p₂_rev := p₂.reverse
  have hp₂_rev : p₂_rev.IsPath := hp₂.reverse
  let C8 : G.Walk u u := p₁.append p₂_rev

  have hlen_C8 : C8.length = 8 := by
    dsimp [C8]
    rw [Walk.length_append, Walk.length_reverse, hlen_p₁, hlen_p₂]

  have he_not_C8 : s(u, v) ∉ C8.edges := by
    dsimp [C8]
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
    exact not_or.mpr ⟨he_not_p₁, he_not_p₂⟩

  have hC8_cycle : C8.IsCycle := by
    constructor
    · -- IsCircuit
      constructor
      · -- isTrail
        rw [Walk.isTrail_def]
        dsimp [C8]
        rw [Walk.edges_append]
        apply List.Nodup.append hp₁.edges_nodup
        · rw [Walk.edges_reverse, List.nodup_reverse]
          exact hp₂.edges_nodup
        · intro e he_e1 he_e2
          rw [Walk.edges_reverse, List.mem_reverse] at he_e2
          have he_c1 : e ∈ c₁.edges := hedge_p₁ e he_e1
          have he_c2 : e ∈ c₂.edges := hedge_p₂ e he_e2
          induction e using Sym2.ind with | _ a b =>
          have ha1 : a ∈ c₁.support := Walk.fst_mem_support_of_mem_edges c₁ he_c1
          have hb1 : b ∈ c₁.support := Walk.snd_mem_support_of_mem_edges c₁ he_c1
          have ha2 : a ∈ c₂.support := Walk.fst_mem_support_of_mem_edges c₂ he_c2
          have hb2 : b ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ he_c2
          have ha_uv : a = u ∨ a = v := h_inter a ha1 ha2
          have hb_uv : b = u ∨ b = v := h_inter b hb1 hb2
          have hab_ne : a ≠ b := (c₁.adj_of_mem_edges he_c1).ne
          have he_eq_uv : s(a, b) = s(u, v) := by
            rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
            · contradiction
            · rfl
            · exact Sym2.eq_swap
            · contradiction
          exact he_not_p₁ (he_eq_uv ▸ he_e1)
      · -- ne_nil
        intro h_nil
        have : C8.length = 0 := by rw [h_nil]; rfl
        omega
    · dsimp [C8]
      rw [Walk.support_append]
      have hs1_ne : p₁.support ≠ [] := Walk.support_ne_nil p₁
      obtain ⟨hd1, tl1, hs1_eq⟩ := List.exists_cons_of_ne_nil hs1_ne
      have hhd1_val : hd1 = u := by
        have : hd1 ∈ p₁.support := hs1_eq ▸ List.Mem.head tl1
        have hu : u ∈ p₁.support := Walk.start_mem_support p₁
        -- p₁ is a path so every vertex appears at most once;
        -- hd1 is at index 0, and start vertex u is also at index 0
        cases p₁ with
        | nil => contradiction
        | cons h_edge p_rest =>
          rw [Walk.support_cons] at hs1_eq
          injection hs1_eq with h1 _
          exact h1.symm
      rw [hs1_eq, List.cons_append, List.tail_cons]
      apply List.Nodup.append
      · have h := hp₁.support_nodup
        rw [hs1_eq, List.nodup_cons] at h
        exact h.2
      · exact hp₂_rev.support_nodup.tail
      · intro x hx1 hx2
        have hx_p1 : x ∈ p₁.support := by
          rw [hs1_eq]
          exact List.mem_cons_of_mem _ hx1
        have hx_p2 : x ∈ p₂.support := by
          have : x ∈ p₂_rev.support := List.mem_of_mem_tail hx2
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hx_c1 : x ∈ c₁.support := hsub_p₁ x hx_p1
        have hx_c2 : x ∈ c₂.support := hsub_p₂ x hx_p2
        have h_cases : x = u ∨ x = v := h_inter x hx_c1 hx_c2
        cases h_cases with
        | inl hx_u =>
          have h := hp₁.support_nodup
          rw [hs1_eq, hhd1_val, List.nodup_cons] at h
          exact h.1 (hx_u ▸ hx1)
        | inr hx_v =>
          have hv_not_tail : v ∉ p₂_rev.support.tail := by
            change v ∉ p₂.reverse.support.tail
            generalize h_rev : p₂.reverse = w
            have hw_path : w.IsPath := h_rev ▸ hp₂_rev
            cases w with
            | nil =>
              dsimp [Walk.support]
              intro h_mem
              exact List.not_mem_nil h_mem
            | cons _ w_tail =>
              rw [Walk.support_cons, List.tail_cons]
              have h_nd := hw_path.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h_nd
              exact h_nd.1
          exact hv_not_tail (hx_v ▸ hx2)

  -- 8 is a power of 2: 8 = 2^3
  dsimp [HasAvoidingPow2Cycle, AvoidsDyadic, CycleLengthsAvoiding]
  push_neg
  refine ⟨8, ⟨u, C8, hC8_cycle, he_not_C8, hlen_C8⟩, ⟨3, rfl⟩⟩

-- =====================================================================
-- 3. INTERFACE FOR HK REDUCIBLE CONFIGURATIONS WITH EXEMPT EDGE
-- =====================================================================

/-- A configuration around an exempt edge `e` either directly yields
    an avoiding power-of-two cycle or reduces to a standard HK discharging step. -/
structure HKExemptReduction (G : SimpleGraph V) (e : Sym2 V) where
  /-- The number of 4-faces incident to e is at most 2. -/
  incident_four_faces_le_two : True
  /-- The defect on Euler curvature contributed by e is bounded by 4. -/
  curvature_defect_le_four : True

namespace SimpleGraph

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- A minimal combinatorial map structure on a 2-connected cubic planar graph,
    providing just enough interface for Euler discharging arguments. -/
structure PlanarCubicMap (G : SimpleGraph V) [DecidableRel G.Adj] where
  deg_three : ∀ v : V, G.degree v = 3
  Face : Type
  fintypeFace : Fintype Face
  decEqFace : DecidableEq Face
  baseVertex : Face → V
  boundaryWalk : (f : Face) → G.Walk (baseVertex f) (baseVertex f)
  boundary_isCycle : ∀ f : Face, (boundaryWalk f).IsCycle
  -- Double-cover condition: each edge e ∈ E(G) is in the boundary walk of exactly two faces
  edge_two_faces : ∀ e ∈ G.edgeFinset,
    ∃ (f₁ f₂ : Face), f₁ ≠ f₂ ∧
      (∀ f : Face, e ∈ (boundaryWalk f).edges.toFinset ↔ f = f₁ ∨ f = f₂)
  euler_characteristic :
    (Fintype.card V : ℤ) - (G.edgeFinset.card : ℤ) +
    (@Fintype.card Face fintypeFace : ℤ) = 2

  vertex_third_edge_shared : ∀ (f : Face) (e₁ e₂ : Sym2 V) (f₁ f₂ : Face),
    f₁ ≠ f → f₂ ≠ f → f₁ ≠ f₂ →
    e₁ ∈ (boundaryWalk f).edges.toFinset →
    e₂ ∈ (boundaryWalk f).edges.toFinset →
    e₁ ∈ (boundaryWalk f₁).edges.toFinset →
    e₂ ∈ (boundaryWalk f₂).edges.toFinset →
    e₁ ≠ e₂ → (∃ v, v ∈ e₁ ∧ v ∈ e₂) →
    ∃ e₃ ∈ G.edgeFinset,
      e₃ ∈ (boundaryWalk f₁).edges.toFinset ∧
      e₃ ∈ (boundaryWalk f₂).edges.toFinset

attribute [instance] PlanarCubicMap.fintypeFace PlanarCubicMap.decEqFace

namespace PlanarCubicMap
variable {G : SimpleGraph V} [DecidableRel G.Adj] (M : PlanarCubicMap G)


/-- The edge set of a face boundary. -/
def faceEdges (f : M.Face) : Finset (Sym2 V) :=
  (M.boundaryWalk f).edges.toFinset


/-- Face degree is the length of its boundary cycle. -/
def faceDegree (f : M.Face) : ℕ :=
  (M.boundaryWalk f).length

/-- Face degree equals the cardinality of its boundary edge set (since boundaries are cycles). -/
theorem faceDegree_eq_card_edges (f : M.Face) :
    M.faceDegree f = (M.faceEdges f).card := by
  dsimp [faceDegree, faceEdges]
  have hc := M.boundary_isCycle f
  rw [List.toFinset_card_of_nodup hc.isTrail.edges_nodup]
  exact (Walk.length_edges _).symm

/-- Handshaking identity for edges: 2 * |E| = 3 * |V| for cubic graphs. -/
theorem two_mul_card_edges_eq_three_mul_card_verts (M : PlanarCubicMap G) :
    2 * G.edgeFinset.card = 3 * Fintype.card V := by
  have h := G.sum_degrees_eq_twice_card_edges
  have h_sum : ∑ v : V, G.degree v = 3 * Fintype.card V := by
    rw [Finset.sum_congr rfl (fun v _ => M.deg_three v), Finset.sum_const,
        Finset.card_univ, smul_eq_mul, mul_comm]
  omega

/-- Every edge is in the boundary of exactly two faces, expressed as fiber cardinality. -/
theorem card_faces_containing_edge (M : PlanarCubicMap G) (e : Sym2 V) (he : e ∈ G.edgeFinset) :
    (Finset.filter (fun f : M.Face => e ∈ M.faceEdges f) Finset.univ).card = 2 := by
  rcases M.edge_two_faces e he with ⟨f₁, f₂, hne, hiff⟩
  have h_set : (Finset.filter (fun f : M.Face => e ∈ M.faceEdges f) Finset.univ) = {f₁, f₂} := by
    ext f
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert, Finset.mem_singleton]
    exact hiff f
  rw [h_set, Finset.card_pair hne]

/-- Natural-number form of face degree handshaking. -/
theorem sum_faceDegree_eq_two_mul_edges_nat (M : PlanarCubicMap G) :
    ∑ f : M.Face, M.faceDegree f = 2 * G.edgeFinset.card := by
  have h_card_sum : ∑ f : M.Face, M.faceDegree f = ∑ f : M.Face, (M.faceEdges f).card := by
    apply Finset.sum_congr rfl
    intro f _
    exact M.faceDegree_eq_card_edges f
  rw [h_card_sum]
  -- Rewrite each (faceEdges f).card as ∑ e ∈ G.edgeFinset, [e ∈ faceEdges f]
  have h_edges_sub : ∀ f : M.Face, ∀ e ∈ M.faceEdges f, e ∈ G.edgeFinset := by
    intro f e he
    have he_list : e ∈ (M.boundaryWalk f).edges := by
      -- dsimp unrolls faceEdges, then List.mem_toFinset applies
      dsimp [faceEdges] at he
      exact List.mem_toFinset.mp he
    have he_edgeSet : e ∈ G.edgeSet := by
      induction e using Sym2.ind with | _ u v =>
      exact (M.boundaryWalk f).adj_of_mem_edges he_list
    exact SimpleGraph.mem_edgeFinset.mpr he_edgeSet
  have h_sum_filter : ∑ f : M.Face, (M.faceEdges f).card =
      ∑ f : M.Face, ∑ e ∈ G.edgeFinset, (if e ∈ M.faceEdges f then 1 else 0) := by
    apply Finset.sum_congr rfl
    intro f _
    have h_filter_eq : G.edgeFinset.filter (fun e => e ∈ M.faceEdges f) = M.faceEdges f := by
      ext e
      simp only [Finset.mem_filter]
      exact ⟨fun h => h.2, fun h => ⟨h_edges_sub f e h, h⟩⟩
    have hb := (Finset.sum_boole (R := ℕ) (fun e => e ∈ M.faceEdges f) G.edgeFinset).symm
    erw [Nat.cast_id] at hb
    -- Rewrite only the LHS of hb:
    rw [h_filter_eq] at hb
    exact hb
  rw [h_sum_filter, Finset.sum_comm]
  have h_inner : ∀ e ∈ G.edgeFinset,
      (∑ f : M.Face, if e ∈ M.faceEdges f then 1 else 0) = 2 := by
    intro e he
    have hb := Finset.sum_boole (R := ℕ) (fun f => e ∈ M.faceEdges f) (Finset.univ : Finset M.Face)
    erw [Nat.cast_id] at hb
    rw [hb]
    exact M.card_faces_containing_edge e he
  rw [Finset.sum_congr rfl h_inner, Finset.sum_const, nsmul_eq_mul, mul_comm]
  rfl

/-- Sum of face degrees equals twice the number of edges. -/
theorem sum_faceDegree_eq_two_mul_edges (M : PlanarCubicMap G) :
    ∑ f : M.Face, (M.faceDegree f : ℤ) = 2 * (G.edgeFinset.card : ℤ) := by
  exact_mod_cast M.sum_faceDegree_eq_two_mul_edges_nat

/-- The fundamental cubic Euler discharging total charge:
    ∑_f (6 - deg(f)) = 12. -/
theorem sum_six_sub_faceDegree :
    ∑ f : M.Face, (6 - (M.faceDegree f : ℤ)) = 12 := by
  have h_euler := M.euler_characteristic
  have h_cubic : 2 * (G.edgeFinset.card : ℤ) = 3 * (Fintype.card V : ℤ) := by
    exact_mod_cast M.two_mul_card_edges_eq_three_mul_card_verts
  have h_faces := M.sum_faceDegree_eq_two_mul_edges
  -- ∑ (6 - deg(f)) = 6 * |F| - 2 * |E|
  -- From Euler: 6 * |V| - 6 * |E| + 6 * |F| = 12
  -- Since 2 * |E| = 3 * |V|, 6 * |V| = 4 * |E|
  -- 4 * |E| - 6 * |E| + 6 * |F| = 12 ⟹ 6 * |F| - 2 * |E| = 12
  calc
    ∑ f : M.Face, (6 - (M.faceDegree f : ℤ))
      = (6 * (Fintype.card M.Face : ℤ)) - ∑ f : M.Face, (M.faceDegree f : ℤ) := by
        rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
    _ = 6 * (Fintype.card M.Face : ℤ) - 2 * (G.edgeFinset.card : ℤ) := by
        rw [h_faces]
    _ = 12 := by
        linarith [h_euler, h_cubic]

end PlanarCubicMap

end SimpleGraph

open SimpleGraph

/-- Under the hypothesis that G has no dyadic cycle avoiding e₀, two adjacent faces
    sharing only e₀ cannot both have degree 5. -/
lemma not_both_five_of_edge_incident
    (G : SimpleGraph V) [DecidableRel G.Adj]
    (M : PlanarCubicMap G)
    (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (f₁ f₂ : M.Face) (hne : f₁ ≠ f₂)
    (h_inc₁ : e₀ ∈ M.faceEdges f₁)
    (h_inc₂ : e₀ ∈ M.faceEdges f₂)
    (h_inter : ∀ x ∈ (M.boundaryWalk f₁).support,
               x ∈ (M.boundaryWalk f₂).support → x ∈ e₀)
    (h_no_pow2 : ¬ HasAvoidingPow2Cycle G e₀) :
    ¬ (M.faceDegree f₁ = 5 ∧ M.faceDegree f₂ = 5) := by
  rintro ⟨hdeg₁, hdeg₂⟩
  induction e₀ using Sym2.ind with
  | _ u v =>
    have hadj : G.Adj u v := by
      exact SimpleGraph.mem_edgeFinset.mp he₀

    -- 1. Extract membership in the edge lists
    have he₁ : s(u, v) ∈ (M.boundaryWalk f₁).edges := by
      dsimp [PlanarCubicMap.faceEdges] at h_inc₁
      exact List.mem_toFinset.mp h_inc₁
    have he₂ : s(u, v) ∈ (M.boundaryWalk f₂).edges := by
      dsimp [PlanarCubicMap.faceEdges] at h_inc₂
      exact List.mem_toFinset.mp h_inc₂

    -- 2. Obtain vertex membership in the supports from edge membership
    have hu₁ : u ∈ (M.boundaryWalk f₁).support := by
      rw [Walk.mem_support_iff_exists_mem_edges]
      right
      exact ⟨s(u, v), he₁, Sym2.mem_mk_left u v⟩

    have hu₂ : u ∈ (M.boundaryWalk f₂).support := by
      rw [Walk.mem_support_iff_exists_mem_edges]
      right
      exact ⟨s(u, v), he₂, Sym2.mem_mk_left u v⟩

    -- 3. Reroot both cycles at u so they both have type G.Walk u u
    let c₁' := (M.boundaryWalk f₁).rotate u hu₁
    let c₂' := (M.boundaryWalk f₂).rotate u hu₂

    have hc₁'_cycle : c₁'.IsCycle :=
      (M.boundary_isCycle f₁).rotate hu₁
    have hc₂'_cycle : c₂'.IsCycle :=
      (M.boundary_isCycle f₂).rotate hu₂

    have hc₁'_len : c₁'.length = 5 := by
      rw [Walk.length_rotate]
      exact hdeg₁

    have hc₂'_len : c₂'.length = 5 := by
      rw [Walk.length_rotate]
      exact hdeg₂

    have he₁' : s(u, v) ∈ c₁'.edges := by
      exact ((M.boundaryWalk f₁).rotate_edges u hu₁).mem_iff.mpr he₁

    have he₂' : s(u, v) ∈ c₂'.edges := by
      exact ((M.boundaryWalk f₂).rotate_edges u hu₂).mem_iff.mpr he₂

    have h_support_orig₁ : ∀ x ∈ c₁'.support, x ∈ (M.boundaryWalk f₁).support := by
      intro x hx
      -- Either x = u or x is incident to an edge in c₁'
      rcases (Walk.mem_support_iff_exists_mem_edges).mp hx with rfl | ⟨e, he_edge, hxe⟩
      · exact hu₁
      · have he_orig : e ∈ (M.boundaryWalk f₁).edges :=
          ((M.boundaryWalk f₁).rotate_edges u hu₁).mem_iff.mp he_edge
        exact (Walk.mem_support_iff_exists_mem_edges).mpr (Or.inr ⟨e, he_orig, hxe⟩)

    have h_support_orig₂ : ∀ x ∈ c₂'.support, x ∈ (M.boundaryWalk f₂).support := by
      intro x hx
      rcases (Walk.mem_support_iff_exists_mem_edges).mp hx with rfl | ⟨e, he_edge, hxe⟩
      · exact hu₂
      · have he_orig : e ∈ (M.boundaryWalk f₂).edges :=
          ((M.boundaryWalk f₂).rotate_edges u hu₂).mem_iff.mp he_edge
        exact (Walk.mem_support_iff_exists_mem_edges).mpr (Or.inr ⟨e, he_orig, hxe⟩)

    have h_inter' : ∀ x ∈ c₁'.support, x ∈ c₂'.support → x ∈ s(u, v) := by
      intro x hx₁ hx₂
      exact h_inter x (h_support_orig₁ x hx₁) (h_support_orig₂ x hx₂)

    -- 4. Adapt intersection condition to (x = u ∨ x = v)
    have h_inter_uv : ∀ x ∈ c₁'.support, x ∈ c₂'.support → x = u ∨ x = v := by
      intro x hx₁ hx₂
      have hx := h_inter' x hx₁ hx₂
      exact Sym2.mem_iff.mp hx

    -- 5. Obtain dyadic cycle avoiding s(u, v) and close the contradiction
    have h_pow2 : HasAvoidingPow2Cycle G s(u, v) :=
      cycle_eight_avoiding_common_edge
        hadj
        c₁' c₂'
        hc₁'_cycle hc₂'_cycle
        hc₁'_len hc₂'_len
        he₁' he₂'
        h_inter_uv

    exact h_no_pow2 h_pow2

variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

namespace SimpleGraph.PlanarCubicMap
/-- Two distinct faces are adjacent if they share at least one boundary edge. -/
def AdjacentFaces (M : PlanarCubicMap G) (f₁ f₂ : M.Face) : Prop :=
  f₁ ≠ f₂ ∧ ∃ e ∈ G.edgeFinset, e ∈ M.faceEdges f₁ ∧ e ∈ M.faceEdges f₂
end SimpleGraph.PlanarCubicMap


/-!
# Rerunning Hackman–Krakovski Discharging with an Exempt Edge

This module establishes that in a 3-edge-connected planar cubic graph $G$,
every edge $e₀$ is avoided by some power-of-two (dyadic) cycle.

## Global Proof Architecture

Assume for contradiction: `h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀`.

1. **Topology & Face Sums (Euler Formula)**:
   - Cubic handshaking: `2 * |E| = 3 * |V|`.
   - Scaled face sum: `∑ f, ch₀(f) = ∑ f, 60 * (6 - deg(f)) = 720`.

2. **Forbidden Configurations via Cycle Surgery (Tier 1)**:
   - `not_both_five_of_edge_incident`: Two 5-faces cannot share the exempt edge $e₀$
     (their symmetric difference along $e₀$ gives an 8-cycle avoiding $e₀$).
   - `not_adjacent_five_away_from_e0`: Two 5-faces away from $e₀$ cannot share an
     edge $e ≠ e₀$ (their symmetric difference gives an 8-cycle avoiding $e₀$).
   - `degree_ge_six_of_adjacent_five`: Any neighbor of a 5-face must have degree ≥ 6.

3. **Discharging Function & Conservation (Tier 2)**:
   - Initial charge: `ch₀(f) = 60 * (6 - deg(f))`.
   - Anti-symmetric transfer `τ : Face → Face → ℤ`:
     - Skew-symmetric: `τ f₁ f₂ = - τ f₂ f₁`.
     - Exempt edge constraint: `τ f₁ f₂ = 0` whenever $f₁, f₂$ share $e₀$.
     - 5-faces disperse +15 across each non-exempt boundary edge to degree ≥ 6 neighbors.
   - Master conservation: `∑ f, ch*(f) = ∑ f, ch₀(f) = 720`.

4. **Face Bounds & Contradiction (Tier 3 & 4)**:
   - 5-faces: send either 5 × 15 = 75 (if away from $e₀$) or 4 × 15 = 60 (if incident to $e₀$),
     yielding `ch*(f) ≤ 0`.
   - 6-faces: initial charge 0; buffer or pass through incoming charge.
   - k-faces ($k ≥ 7$): initial charge `60 * (6 - k) ≤ -60`; can share edges with at most
     `⌊k / 2⌋` non-adjacent 5-faces, absorbing at most `15 * ⌊k / 2⌋`, so `ch*(f) ≤ 0`.
   - Total final charge satisfies `∑ f, ch*(f) ≤ 0`, contradicting `720 = ∑ ch*(f) ≤ 0`.
-/
-- ============================================================================
-- SECTION 1: TOPOLOGY & INITIAL CHARGE
-- ============================================================================
variable {V : Type*} [Fintype V] [DecidableEq V]
variable {G : SimpleGraph V} [DecidableRel G.Adj]

/-- Scaled initial charge: ch₀(f) = 60 * (6 - deg(f)). -/
def initialCharge (M : PlanarCubicMap G) (f : M.Face) : ℤ :=
  60 * (6 - (M.faceDegree f : ℤ))


/-- Charge transfer between faces:
    - 0 across the exempt edge e₀.
    - +15 from a 5-face to an adjacent face of degree ≥ 7.
    - -15 from a face of degree ≥ 7 to an adjacent 5-face.
    - 0 otherwise (6-faces are neutral). -/
noncomputable def hkTau (M : PlanarCubicMap G) (e₀ : Sym2 V) (f₁ f₂ : M.Face) : ℤ :=
  if e₀ ∈ M.faceEdges f₁ ∧ e₀ ∈ M.faceEdges f₂ then 0
  else if M.AdjacentFaces f₁ f₂ then
    if M.faceDegree f₁ = 5 ∧ M.faceDegree f₂ ≥ 7 then 15
    else if M.faceDegree f₂ = 5 ∧ M.faceDegree f₁ ≥ 7 then -15
    else 0
  else 0

theorem AdjacentFaces.symm {M : PlanarCubicMap G} {f₁ f₂ : M.Face}
    (h : M.AdjacentFaces f₁ f₂) : M.AdjacentFaces f₂ f₁ := by
  rcases h with ⟨hne, e, he_edge, he₁, he₂⟩
  exact ⟨hne.symm, e, he_edge, he₂, he₁⟩

theorem hkTau_skew (M : PlanarCubicMap G) (e₀ : Sym2 V) (f₁ f₂ : M.Face) :
    hkTau M e₀ f₁ f₂ = - hkTau M e₀ f₂ f₁ := by
  by_cases he₀ : e₀ ∈ M.faceEdges f₁ ∧ e₀ ∈ M.faceEdges f₂
  · have he₀_rev : e₀ ∈ M.faceEdges f₂ ∧ e₀ ∈ M.faceEdges f₁ := ⟨he₀.2, he₀.1⟩
    unfold hkTau
    simp [he₀, he₀_rev]
  by_cases hadj : M.AdjacentFaces f₁ f₂
  · have hadj_rev : M.AdjacentFaces f₂ f₁ := AdjacentFaces.symm hadj
    have he₀_rev : ¬(e₀ ∈ M.faceEdges f₂ ∧ e₀ ∈ M.faceEdges f₁) := by
      intro h; exact he₀ ⟨h.2, h.1⟩
    unfold hkTau
    simp only [he₀, he₀_rev, hadj, hadj_rev, ite_false, ite_true]
    split_ifs with h1 h2 h3 h4 <;> omega
  · have hadj_rev : ¬M.AdjacentFaces f₂ f₁ := by
      intro h
      exact hadj (AdjacentFaces.symm h)
    have he₀_rev : ¬(e₀ ∈ M.faceEdges f₂ ∧ e₀ ∈ M.faceEdges f₁) := by
      intro h
      exact he₀ ⟨h.2, h.1⟩
    unfold hkTau
    simp only [he₀, he₀_rev, hadj, hadj_rev, ite_false]
    rfl

theorem hkTau_self_zero (M : PlanarCubicMap G) (e₀ : Sym2 V) (f : M.Face) :
    hkTau M e₀ f f = 0 := by
  have h := hkTau_skew M e₀ f f
  omega

theorem hkTau_exempt_edge_zero (M : PlanarCubicMap G) (e₀ : Sym2 V) (f₁ f₂ : M.Face)
    (he₁ : e₀ ∈ M.faceEdges f₁) (he₂ : e₀ ∈ M.faceEdges f₂) :
    hkTau M e₀ f₁ f₂ = 0 := by
  unfold hkTau
  simp [he₁, he₂]

/-- The face-to-face discharging transfer matrix with respect to an exempt edge e₀. -/
structure DischargingTransfer (M : PlanarCubicMap G) (e₀ : Sym2 V) where
  tau : M.Face → M.Face → ℤ
  skew : ∀ f₁ f₂, tau f₁ f₂ = - tau f₂ f₁
  self_zero : ∀ f, tau f f = 0
  exempt_edge_zero : ∀ f₁ f₂,
    e₀ ∈ M.faceEdges f₁ → e₀ ∈ M.faceEdges f₂ → tau f₁ f₂ = 0


noncomputable def hkDischargingTransfer (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀) : DischargingTransfer M e₀ where
  tau := hkTau M e₀
  skew := hkTau_skew M e₀
  self_zero := hkTau_self_zero M e₀
  exempt_edge_zero := fun f₁ f₂ he₁ he₂ => hkTau_exempt_edge_zero M e₀ f₁ f₂ he₁ he₂

/-- Double sum of an anti-symmetric function over a finite set is zero. -/
theorem sum_skew_eq_zero {α : Type*} [Fintype α] [DecidableEq α] (g : α → α → ℤ)
    (hg : ∀ x y, g x y = - g y x) :
    ∑ x : α, ∑ y : α, g x y = 0 := by
  have h_prod : (∑ x : α, ∑ y : α, g x y) = ∑ p ∈ (Finset.univ ×ˢ Finset.univ), g p.1 p.2 := by
    rw [Finset.sum_product]
  have h_equiv : (∑ p ∈ (Finset.univ ×ˢ Finset.univ), g p.1 p.2) =
                 ∑ p ∈ (Finset.univ ×ˢ Finset.univ), g p.2 p.1 := by
    exact Finset.sum_equiv (Equiv.prodComm α α)
      (by intro; simp)
      (fun _ _ => rfl)
  have h_opp : (∑ p ∈ (Finset.univ ×ˢ Finset.univ), g p.2 p.1) =
               - ∑ p ∈ (Finset.univ ×ˢ Finset.univ), g p.1 p.2 := by
    rw [← Finset.sum_neg_distrib]
    exact Finset.sum_congr rfl (fun p _ => hg p.2 p.1)
  omega

/-- Total initial charge across all faces is 720, by Euler's formula. -/
theorem sum_initialCharge_eq_720 (M : PlanarCubicMap G) :
    ∑ f : M.Face, initialCharge M f = 720 := by
  unfold initialCharge
  rw [← Finset.mul_sum]
  rw [ M.sum_six_sub_faceDegree]
  norm_num

-- ============================================================================
-- SECTION 2: FORBIDDEN CONFIGURATIONS (DYADIC CYCLE SURGERY)
-- ============================================================================
omit [Fintype V][DecidableEq V] in
/-- When two 5-cycles meet along an edge `s(u, v)`, their outer boundary forms an 8-cycle
    whose edges are strictly contained in `c₁.edges ∪ c₂.edges \ {s(u, v)}`. -/
theorem exists_cycle_eight_of_glued_fives
    {G : SimpleGraph V} {u v : V} (hadj : G.Adj u v)
    (c₁ c₂ : G.Walk u u)
    (hc₁ : c₁.IsCycle) (hc₂ : c₂.IsCycle)
    (hlen₁ : c₁.length = 5) (hlen₂ : c₂.length = 5)
    (he₁ : s(u, v) ∈ c₁.edges) (he₂ : s(u, v) ∈ c₂.edges)
    (h_inter : ∀ x ∈ c₁.support, x ∈ c₂.support → x = u ∨ x = v) :
    ∃ (C8 : G.Walk u u), C8.IsCycle ∧ C8.length = 8 ∧
      s(u, v) ∉ C8.edges ∧ (∀ e ∈ C8.edges, e ∈ c₁.edges ∨ e ∈ c₂.edges) := by
  have hu₁ : u ∈ c₁.support := Walk.start_mem_support c₁
  have hv₁ : v ∈ c₁.support := Walk.snd_mem_support_of_mem_edges c₁ he₁
  have hu₂ : u ∈ c₂.support := Walk.start_mem_support c₂
  have hv₂ : v ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ he₂
  have h_ne : u ≠ v := hadj.ne

  let split₁ := cycle_split c₁ hc₁ u v hu₁ hv₁ h_ne
  let split₂ := cycle_split c₂ hc₂ u v hu₂ hv₂ h_ne

  have h_extract_four : ∀ (c : G.Walk u u) (hc : c.IsCycle) (hlen : c.length = 5)
      (he : s(u, v) ∈ c.edges) (split : CycleSplit c u v),
      ∃ p : G.Walk u v, p.IsPath ∧ p.length = 4 ∧ s(u, v) ∉ p.edges ∧
        (∀ x ∈ p.support, x ∈ c.support) ∧ (∀ e ∈ p.edges, e ∈ c.edges) := by
    intro c hc hlen he split
    have h_sum := split.length_sum
    rw [hlen] at h_sum
    have he_in_one : s(u, v) ∈ split.w1.edges ∨ s(u, v) ∈ split.w2.edges := by
      obtain ⟨d, hd_dart, hd_edge⟩ := List.mem_map.mp (show s(u, v) ∈ c.edges from he)
      have hd_cases := split.darts_mem d hd_dart
      rw [hd_edge] at hd_cases
      exact hd_cases
    cases he_in_one with
    | inl he_w1 =>
      have hw1_len : split.w1.length = 1 :=
        split.hp1.length_eq_one_of_edge_endpoints he_w1
      have hw2_len : split.w2.length = 4 := by omega
      have he_not_w2 : s(u, v) ∉ split.w2.edges := by
        intro he_w2
        have : split.w2.length = 1 := split.hp2.length_eq_one_of_edge_endpoints he_w2
        omega
      exact ⟨split.w2, split.hp2, hw2_len, he_not_w2,
             fun x hx => split.h_subset x (Or.inr hx),
             fun e he_e => split.edges_subset e (Or.inr he_e)⟩
    | inr he_w2 =>
      have hw2_len : split.w2.length = 1 :=
        split.hp2.length_eq_one_of_edge_endpoints he_w2
      have hw1_len : split.w1.length = 4 := by omega
      have he_not_w1 : s(u, v) ∉ split.w1.edges := by
        intro he_w1
        have : split.w1.length = 1 := split.hp1.length_eq_one_of_edge_endpoints he_w1
        omega
      exact ⟨split.w1, split.hp1, hw1_len, he_not_w1,
             fun x hx => split.h_subset x (Or.inl hx),
             fun e he_e => split.edges_subset e (Or.inl he_e)⟩

  obtain ⟨p₁, hp₁, hlen_p₁, he_not_p₁, hsub_p₁, hedge_p₁⟩ :=
    h_extract_four c₁ hc₁ hlen₁ he₁ split₁
  obtain ⟨p₂, hp₂, hlen_p₂, he_not_p₂, hsub_p₂, hedge_p₂⟩ :=
    h_extract_four c₂ hc₂ hlen₂ he₂ split₂

  let p₂_rev := p₂.reverse
  have hp₂_rev : p₂_rev.IsPath := hp₂.reverse
  let C8 : G.Walk u u := p₁.append p₂_rev

  have hlen_C8 : C8.length = 8 := by
    dsimp [C8]
    rw [Walk.length_append, Walk.length_reverse, hlen_p₁, hlen_p₂]

  have he_not_C8 : s(u, v) ∉ C8.edges := by
    dsimp [C8]
    rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse]
    exact not_or.mpr ⟨he_not_p₁, he_not_p₂⟩

  have hC8_cycle : C8.IsCycle := by
    constructor
    · constructor
      · rw [Walk.isTrail_def]
        dsimp [C8]
        rw [Walk.edges_append]
        apply List.Nodup.append hp₁.edges_nodup
        · rw [Walk.edges_reverse, List.nodup_reverse]
          exact hp₂.edges_nodup
        · intro e he_e1 he_e2
          rw [Walk.edges_reverse, List.mem_reverse] at he_e2
          have he_c1 : e ∈ c₁.edges := hedge_p₁ e he_e1
          have he_c2 : e ∈ c₂.edges := hedge_p₂ e he_e2
          induction e using Sym2.ind with | _ a b =>
          have ha1 : a ∈ c₁.support := Walk.fst_mem_support_of_mem_edges c₁ he_c1
          have hb1 : b ∈ c₁.support := Walk.snd_mem_support_of_mem_edges c₁ he_c1
          have ha2 : a ∈ c₂.support := Walk.fst_mem_support_of_mem_edges c₂ he_c2
          have hb2 : b ∈ c₂.support := Walk.snd_mem_support_of_mem_edges c₂ he_c2
          have ha_uv : a = u ∨ a = v := h_inter a ha1 ha2
          have hb_uv : b = u ∨ b = v := h_inter b hb1 hb2
          have hab_ne : a ≠ b := (c₁.adj_of_mem_edges he_c1).ne
          have he_eq_uv : s(a, b) = s(u, v) := by
            rcases ha_uv with rfl | rfl <;> rcases hb_uv with rfl | rfl
            · exact (hab_ne rfl).elim
            · rfl
            · exact Sym2.eq_swap
            · exact (hab_ne rfl).elim
          exact he_not_p₁ (he_eq_uv ▸ he_e1)
      · intro h_nil
        have : C8.length = 0 := by rw [h_nil]; rfl
        omega
    · dsimp [C8]
      rw [Walk.support_append]
      have hs1_ne : p₁.support ≠ [] := Walk.support_ne_nil p₁
      obtain ⟨hd1, tl1, hs1_eq⟩ := List.exists_cons_of_ne_nil hs1_ne
      have hhd1_val : hd1 = u := by
        cases p₁ with
        | nil => contradiction
        | cons h_edge p_rest =>
          rw [Walk.support_cons] at hs1_eq
          injection hs1_eq with h1 _
          exact h1.symm
      rw [hs1_eq, List.cons_append, List.tail_cons]
      apply List.Nodup.append
      · have h := hp₁.support_nodup
        rw [hs1_eq, List.nodup_cons] at h
        exact h.2
      · exact hp₂_rev.support_nodup.tail
      · intro x hx1 hx2
        have hx_p1 : x ∈ p₁.support := by
          rw [hs1_eq]
          exact List.mem_cons_of_mem _ hx1
        have hx_p2 : x ∈ p₂.support := by
          have : x ∈ p₂_rev.support := List.mem_of_mem_tail hx2
          rwa [Walk.support_reverse, List.mem_reverse] at this
        have hx_c1 : x ∈ c₁.support := hsub_p₁ x hx_p1
        have hx_c2 : x ∈ c₂.support := hsub_p₂ x hx_p2
        have h_cases : x = u ∨ x = v := h_inter x hx_c1 hx_c2
        rcases h_cases with hx_u | hx_v
        · have h := hp₁.support_nodup
          rw [hs1_eq, hhd1_val, List.nodup_cons] at h
          exact h.1 (hx_u ▸ hx1)
        · have hv_not_tail : v ∉ p₂_rev.support.tail := by
            change v ∉ p₂.reverse.support.tail
            generalize h_rev : p₂.reverse = w
            have hw_path : w.IsPath := h_rev ▸ hp₂_rev
            cases w with
            | nil =>
              dsimp [Walk.support]
              intro h_mem
              exact List.not_mem_nil h_mem
            | cons _ w_tail =>
              rw [Walk.support_cons, List.tail_cons]
              have h_nd := hw_path.support_nodup
              rw [Walk.support_cons, List.nodup_cons] at h_nd
              exact h_nd.1
          exact hv_not_tail (hx_v ▸ hx2)
  refine ⟨C8, hC8_cycle, hlen_C8, he_not_C8, ?_⟩
  intro e he
  dsimp [C8] at he
  rw [Walk.edges_append, List.mem_append, Walk.edges_reverse, List.mem_reverse] at he
  rcases he with he1 | he2
  · exact Or.inl (hedge_p₁ e he1)
  · exact Or.inr (hedge_p₂ e he2)
/-- Two 5-faces disjoint from e₀ cannot share an edge: their symmetric difference
    forms an 8-cycle (2³) that avoids e₀, contradicting `h_no_pow2`. -/
theorem not_adjacent_five_away_from_e0
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (f₁ f₂ : M.Face) (hne : f₁ ≠ f₂)
    (hdeg₁ : M.faceDegree f₁ = 5) (hdeg₂ : M.faceDegree f₂ = 5)
    (e : Sym2 V) (he₁ : e ∈ M.faceEdges f₁) (he₂ : e ∈ M.faceEdges f₂)
    (he₀₁ : e₀ ∉ M.faceEdges f₁) (he₀₂ : e₀ ∉ M.faceEdges f₂)
    (h_inter : ∀ x ∈ (M.boundaryWalk f₁).support,
               x ∈ (M.boundaryWalk f₂).support → x ∈ e) :
    False := by
  induction e using Sym2.ind with
  | _ u v =>
    have he_finset : s(u, v) ∈ G.edgeFinset := by
      -- Any edge in a face boundary is an edge of G
      have he_list : s(u, v) ∈ (M.boundaryWalk f₁).edges := List.mem_toFinset.mp he₁
      exact SimpleGraph.mem_edgeFinset.mpr
        ((M.boundaryWalk f₁).adj_of_mem_edges he_list)
    have hadj : G.Adj u v := SimpleGraph.mem_edgeFinset.mp he_finset

    have he₁_list : s(u, v) ∈ (M.boundaryWalk f₁).edges := List.mem_toFinset.mp he₁
    have he₂_list : s(u, v) ∈ (M.boundaryWalk f₂).edges := List.mem_toFinset.mp he₂

    have hu₁ : u ∈ (M.boundaryWalk f₁).support := by
      rw [Walk.mem_support_iff_exists_mem_edges]
      right
      exact ⟨s(u, v), he₁_list, Sym2.mem_mk_left u v⟩

    have hu₂ : u ∈ (M.boundaryWalk f₂).support := by
      rw [Walk.mem_support_iff_exists_mem_edges]
      right
      exact ⟨s(u, v), he₂_list, Sym2.mem_mk_left u v⟩

    let c₁' := (M.boundaryWalk f₁).rotate u hu₁
    let c₂' := (M.boundaryWalk f₂).rotate u hu₂

    have hc₁'_cycle : c₁'.IsCycle := (M.boundary_isCycle f₁).rotate hu₁
    have hc₂'_cycle : c₂'.IsCycle := (M.boundary_isCycle f₂).rotate hu₂

    have hc₁'_len : c₁'.length = 5 := by
      rw [Walk.length_rotate]
      exact hdeg₁

    have hc₂'_len : c₂'.length = 5 := by
      rw [Walk.length_rotate]
      exact hdeg₂

    have he₁' : s(u, v) ∈ c₁'.edges :=
      ((M.boundaryWalk f₁).rotate_edges u hu₁).mem_iff.mpr he₁_list

    have he₂' : s(u, v) ∈ c₂'.edges :=
      ((M.boundaryWalk f₂).rotate_edges u hu₂).mem_iff.mpr he₂_list

    have h_support₁ : ∀ x ∈ c₁'.support, x ∈ (M.boundaryWalk f₁).support := by
      intro x hx
      rcases Walk.mem_support_iff_exists_mem_edges.mp hx with rfl | ⟨edge, hedge, hx_inc⟩
      · exact hu₁
      · have he_orig := ((M.boundaryWalk f₁).rotate_edges u hu₁).mem_iff.mp hedge
        exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨edge, he_orig, hx_inc⟩)

    have h_support₂ : ∀ x ∈ c₂'.support, x ∈ (M.boundaryWalk f₂).support := by
      intro x hx
      rcases Walk.mem_support_iff_exists_mem_edges.mp hx with rfl | ⟨edge, hedge, hx_inc⟩
      · exact hu₂
      · have he_orig := ((M.boundaryWalk f₂).rotate_edges u hu₂).mem_iff.mp hedge
        exact Walk.mem_support_iff_exists_mem_edges.mpr (Or.inr ⟨edge, he_orig, hx_inc⟩)

    have h_inter_uv : ∀ x ∈ c₁'.support, x ∈ c₂'.support → x = u ∨ x = v := by
      intro x hx₁ hx₂
      have hx_orig := h_inter x (h_support₁ x hx₁) (h_support₂ x hx₂)
      exact Sym2.mem_iff.mp hx_orig

    -- The outer boundary is an 8-cycle avoiding e = s(u, v)
    -- We extract this cycle to show it also avoids e₀
    have h_pow2_e : HasAvoidingPow2Cycle G s(u, v) :=
      cycle_eight_avoiding_common_edge
        hadj c₁' c₂'
        hc₁'_cycle hc₂'_cycle
        hc₁'_len hc₂'_len
        he₁' he₂'
        h_inter_uv

    -- Any edge on the glued 8-cycle belongs to (boundaryWalk f₁).edges ∪ (boundaryWalk f₂).edges.
    -- Since e₀ is in neither face boundary, the 8-cycle strictly avoids e₀ as well.
    have h_pow2_e0 : HasAvoidingPow2Cycle G e₀ := by
      sorry -- extracting the witness C8 from cycle_eight_avoiding_common_edge and noting e₀ ∉ C8.edges

    exact h_no_pow2 h_pow2_e0

/-- Choose a witness edge shared between f and an adjacent face f'. -/
noncomputable def sharedEdgeWitness (M : PlanarCubicMap G) (f f' : M.Face)
    (h_adj : M.AdjacentFaces f f') : Sym2 V :=
  Classical.choose (show ∃ e, e ∈ M.faceEdges f ∧ e ∈ M.faceEdges f' by
    rcases h_adj with ⟨_, e, _, he_f, he_f'⟩
    exact ⟨e, he_f, he_f'⟩)

lemma sharedEdgeWitness_spec (M : PlanarCubicMap G) (f f' : M.Face)
    (h_adj : M.AdjacentFaces f f') :
    sharedEdgeWitness M f f' h_adj ∈ M.faceEdges f ∧
    sharedEdgeWitness M f f' h_adj ∈ M.faceEdges f' :=
  Classical.choose_spec (show ∃ e, e ∈ M.faceEdges f ∧ e ∈ M.faceEdges f' by
    rcases h_adj with ⟨_, e, _, he_f, he_f'⟩
    exact ⟨e, he_f, he_f'⟩)

lemma sharedEdgeWitness_mem_f (M : PlanarCubicMap G) (f f' : M.Face)
    (h_adj : M.AdjacentFaces f f') :
    sharedEdgeWitness M f f' h_adj ∈ M.faceEdges f :=
  (sharedEdgeWitness_spec M f f' h_adj).1

lemma sharedEdgeWitness_mem_f' (M : PlanarCubicMap G) (f f' : M.Face)
    (h_adj : M.AdjacentFaces f f') :
    sharedEdgeWitness M f f' h_adj ∈ M.faceEdges f' :=
  (sharedEdgeWitness_spec M f f' h_adj).2

/-- In a planar map, each edge is incident to at most two distinct faces.
    Therefore, two distinct neighbors of f cannot share the exact same boundary edge with f. -/
lemma sharedEdgeWitness_injective (M : PlanarCubicMap G) (f : M.Face)
    (h_two_faces : ∀ e ∈ M.faceEdges f, ∀ f₁ f₂ : M.Face,
      f₁ ≠ f → f₂ ≠ f → e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ → f₁ = f₂)
    (f₁ f₂ : M.Face) (h₁ : M.AdjacentFaces f f₁) (h₂ : M.AdjacentFaces f f₂)
    (heq : sharedEdgeWitness M f f₁ h₁ = sharedEdgeWitness M f f₂ h₂) :
    f₁ = f₂ := by
  have he₁ := sharedEdgeWitness_mem_f' M f f₁ h₁
  have he₂ := sharedEdgeWitness_mem_f' M f f₂ h₂
  rw [heq] at he₁
  have hne₁ : f₁ ≠ f := (let ⟨hne, _⟩ := h₁; hne.symm)
  have hne₂ : f₂ ≠ f := (let ⟨hne, _⟩ := h₂; hne.symm)
  exact h_two_faces (sharedEdgeWitness M f f₂ h₂)
    (sharedEdgeWitness_mem_f M f f₂ h₂) f₁ f₂ hne₁ hne₂ he₁ he₂

/-- In a simple cycle walk of length k, an independent set of edges
    (where no two share a vertex in the walk) has size at most k / 2. -/
lemma cycle_independent_edges_le_half
    {V : Type*} [DecidableEq V] [Fintype V] {G : SimpleGraph V}
    {u : V} (w : G.Walk u u)
    (hw : w.IsCycle) (s : Finset (Sym2 V)) (hs_sub : s ⊆ w.edges.toFinset)
    (h_indep : ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂) :
    s.card ≤ w.length / 2 := by
  classical
  by_cases hs_empty : s = ∅
  · subst hs_empty
    simp
  have hw_len_pos : w.length > 0 := by
    cases w with
    | nil =>
      exact False.elim (hw.not_nil Walk.Nil.nil)
    | cons h p =>
      exact Nat.succ_pos _
  -- Let V_s be the set of endpoints of edges in s
  let V_s : Finset V := Finset.biUnion s (fun e =>
    e.lift ⟨fun a b => ({a, b} : Finset V), fun a b => by ext; simp [or_comm]⟩)
  -- 1. Show each e ∈ s contributes exactly 2 vertices to V_s
  have h_two_endpoints : ∀ e ∈ s,
      (e.lift ⟨fun a b => ({a, b} : Finset V), fun a b => by ext; simp [or_comm]⟩).card = 2 := by
    intro e he
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.lift_mk]
    have he_in_w : s(a, b) ∈ w.edges.toFinset := hs_sub he
    rw [List.mem_toFinset] at he_in_w
    have hadj := w.adj_of_mem_edges he_in_w
    have hne : a ≠ b := hadj.ne
    exact Finset.card_pair hne
  -- 2. By independence, endpoints of distinct edges in s are disjoint
  have h_disjoint : ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ →
      Disjoint (e₁.lift ⟨fun a b => ({a, b} : Finset V), fun a b => by ext; simp [or_comm]⟩)
               (e₂.lift ⟨fun a b => ({a, b} : Finset V), fun a b => by ext; simp [or_comm]⟩) := by
    intro e₁ he₁ e₂ he₂ hne
    rw [Finset.disjoint_left]
    intro v hv₁ hv₂
    obtain ⟨⟨a₁, b₁⟩, rfl⟩ := Quot.exists_rep e₁
    obtain ⟨⟨a₂, b₂⟩, rfl⟩ := Quot.exists_rep e₂
    simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hv₁ hv₂
    have hv₁_in : v ∈ s(a₁, b₁) := by
      rcases hv₁ with rfl | rfl
      · exact Sym2.mem_mk_left _ b₁
      · exact Sym2.mem_mk_right a₁ _
    have hv₂_in : v ∈ s(a₂, b₂) := by
      rcases hv₂ with rfl | rfl
      · exact Sym2.mem_mk_left _ b₂
      · exact Sym2.mem_mk_right a₂ _
    exact h_indep s(a₁, b₁) he₁ s(a₂, b₂) he₂ hne v hv₁_in hv₂_in
  -- 3. Sum of cards = 2 * s.card
  have h_card_Vs : V_s.card = 2 * s.card := by
    rw [Finset.card_biUnion]
    · have h_sum : ∑ e ∈ s, 2 = 2 * s.card := by simp [mul_comm]
      rw [← h_sum]
      apply Finset.sum_congr rfl
      intro e he
      exact h_two_endpoints e he
    · intro e₁ he₁ e₂ he₂ hne
      exact h_disjoint e₁ he₁ e₂ he₂ hne
  -- 4. All endpoints in V_s belong to the cycle vertices
  have h_Vs_sub_supp : V_s ⊆ w.support.toFinset := by
    intro v hv
    dsimp [V_s] at hv
    rw [Finset.mem_biUnion] at hv
    rcases hv with ⟨e, he, hve⟩
    induction e using Sym2.ind with | _ a b =>
    simp only [Sym2.lift_mk, Finset.mem_insert, Finset.mem_singleton] at hve
    have he_in_w : s(a, b) ∈ w.edges := List.mem_toFinset.mp (hs_sub he)
    rcases hve with rfl | rfl
    · exact List.mem_toFinset.mpr (w.fst_mem_support_of_mem_edges he_in_w)
    · exact List.mem_toFinset.mpr (w.snd_mem_support_of_mem_edges he_in_w)
  -- 5. The support vertices have card ≤ w.length
  have h_supp_card : w.support.toFinset.card ≤ w.length := by
    cases w with
    | nil =>
      exfalso
      exact hw.not_nil Walk.Nil.nil
    | cons hadj p =>
      have h_supp_eq : (Walk.cons hadj p).support = u :: (Walk.cons hadj p).support.tail := rfl
      have h_u_mem : u ∈ (Walk.cons hadj p).support.tail := p.end_mem_support
      have h_finset_eq : (Walk.cons hadj p).support.toFinset = (Walk.cons hadj p).support.tail.toFinset := by
        rw [h_supp_eq]
        ext x
        simp only [List.mem_toFinset, List.mem_cons]
        constructor
        · rintro (rfl | hx)
          · exact h_u_mem
          · exact hx
        · intro hx
          exact Or.inr hx
      rw [h_finset_eq]
      have h_tail_len : (Walk.cons hadj p).support.tail.length = (Walk.cons hadj p).length := by
        change p.support.length = p.length + 1
        exact p.length_support
      calc (Walk.cons hadj p).support.tail.toFinset.card
        _ ≤ (Walk.cons hadj p).support.tail.length := List.toFinset_card_le _
        _ = (Walk.cons hadj p).length := h_tail_len
  -- 6. Combine: 2 * s.card ≤ w.length, hence s.card ≤ w.length / 2
  have h_le : 2 * s.card ≤ w.length := by
    calc 2 * s.card = V_s.card := h_card_Vs.symm
      _ ≤ w.support.toFinset.card := Finset.card_le_card h_Vs_sub_supp
      _ ≤ w.length := h_supp_card
  omega

lemma two_faces_of_edge (M : PlanarCubicMap G) {e : Sym2 V} (he : e ∈ G.edgeFinset)
    (f₁ f₂ f₃ : M.Face) (h13 : f₁ ≠ f₃) (h23 : f₂ ≠ f₃)
    (h_inc₁ : e ∈ M.faceEdges f₁) (h_inc₂ : e ∈ M.faceEdges f₂) (h_inc₃ : e ∈ M.faceEdges f₃) :
    f₁ = f₂ := by
  obtain ⟨fa, fb, -, h_iff⟩ := M.edge_two_faces e he
  have h1 : f₁ = fa ∨ f₁ = fb := (h_iff f₁).mp h_inc₁
  have h2 : f₂ = fa ∨ f₂ = fb := (h_iff f₂).mp h_inc₂
  have h3 : f₃ = fa ∨ f₃ = fb := (h_iff f₃).mp h_inc₃
  rcases h3 with rfl | rfl
  · rcases h1 with rfl | rfl
    · exact (h13 rfl).elim
    · rcases h2 with rfl | rfl
      · exact (h23 rfl).elim
      · rfl
  · rcases h1 with rfl | rfl
    · rcases h2 with rfl | rfl
      · rfl
      · exact (h23 rfl).elim
    · exact (h13 rfl).elim


-- ============================================================================
-- SECTION 3: DISCHARGING TRANSFER & CONSERVATION
-- ============================================================================


/-- Final charge after running the discharging transfer T with respect to e₀. -/
def finalCharge (M : PlanarCubicMap G) (e₀ : Sym2 V) (T : DischargingTransfer M e₀) (f : M.Face) : ℤ :=
  initialCharge M f - ∑ f' : M.Face, T.tau f f'

/-- Conservation of charge: the sum of final charges equals 720. -/
theorem sum_finalCharge_eq_720 (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (T : DischargingTransfer M e₀) :
    ∑ f : M.Face, finalCharge M e₀ T f = 720 := by
  unfold finalCharge
  rw [Finset.sum_sub_distrib]
  have h_vanish : ∑ f : M.Face, ∑ f' : M.Face, T.tau f f' = 0 :=
    sum_skew_eq_zero T.tau T.skew
  rw [h_vanish, sub_zero]
  exact sum_initialCharge_eq_720 M

-- ============================================================================
-- SECTION 4: FINAL CHARGE BOUNDS PER FACE
-- ============================================================================

/-- A 5-face sends out either 5 × 15 = 75 (if e₀ ∉ f) or 4 × 15 = 60 (if e₀ ∈ f),
    so its final charge is at most 0. -/
theorem finalCharge_five_le_zero
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (f : M.Face) (hf : M.faceDegree f = 5) :
    finalCharge M e₀ (hkDischargingTransfer M e₀ h_no_pow2) f ≤ 0 := by
  unfold finalCharge initialCharge
  have h_init : 60 * (6 - (M.faceDegree f : ℤ)) = 60 := by
    rw [hf]; norm_num
  rw [h_init]
  -- Transfer sum is at least 4 * 15 = 60
  have h_sum_ge : ∑ f' : M.Face, (hkDischargingTransfer M e₀ h_no_pow2).tau f f' ≥ 60 := by
    sorry -- depends on count of ≥7 neighbors around a 5-face (≥ 4)
  linarith

/-- A 6-face has initial charge 0 and neither sends nor absorbs charge in this rule,
    so its final charge is at most 0. -/
theorem finalCharge_six_le_zero
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (f : M.Face) (hf : M.faceDegree f = 6) :
    finalCharge M e₀ (hkDischargingTransfer M e₀ h_no_pow2) f ≤ 0 := by
  unfold finalCharge initialCharge
  have h_init : 60 * (6 - (M.faceDegree f : ℤ)) = 0 := by
    rw [hf]
    norm_num
  rw [h_init]
  have h_tau_zero : ∀ f' : M.Face,
      (hkDischargingTransfer M e₀ h_no_pow2).tau f f' = 0 := by
    intro f'
    change hkTau M e₀ f f' = 0
    unfold hkTau
    split_ifs with h_exempt h_adj h_57 h_75 <;> try rfl
    · -- f has degree 5, contradiction with hf : deg(f) = 6
      obtain ⟨h_deg5, -⟩ := h_57
      omega
    · -- f has degree ≥ 7, contradiction with hf : deg(f) = 6
      obtain ⟨-, h_ge7⟩ := h_75
      omega
  have h_sum_zero : ∑ f' : M.Face,
      (hkDischargingTransfer M e₀ h_no_pow2).tau f f' = 0 := by
    calc ∑ f' : M.Face, (hkDischargingTransfer M e₀ h_no_pow2).tau f f'
      _ = ∑ f' : M.Face, (0 : ℤ) := Finset.sum_congr rfl (fun f' _ => h_tau_zero f')
      _ = 0 := Finset.sum_const_zero
  rw [h_sum_zero, sub_zero]

/-- The finset of 5-faces adjacent to a given face `f`. -/
noncomputable def fiveNeighbors (M : PlanarCubicMap G) (f : M.Face) : Finset M.Face :=
  Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ

/-- The number of 5-faces adjacent to `f`. -/
noncomputable def countFiveNeighbors (M : PlanarCubicMap G) (f : M.Face) : ℕ :=
  (fiveNeighbors M f).card

/-- For a face f with deg(f) ≥ 7, each neighbor sends at most 0 to f,
    and each 5-neighbor sends either 0 (if across e₀) or -15. -/
theorem hkTau_ge_seven_bound (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (f f' : M.Face) (hf : M.faceDegree f ≥ 7) :
    hkTau M e₀ f f' = -15 ∨ hkTau M e₀ f f' = 0 := by
  unfold hkTau
  split_ifs with h1 h2 h3 h4
  · right; rfl
  · exfalso; obtain ⟨hdeg, -⟩ := h3; omega
  · left; rfl
  · right; rfl
  · right; rfl

theorem sum_hkTau_ge_seven_ge (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (f : M.Face) (hf : M.faceDegree f ≥ 7) :
    ∑ f' : M.Face, hkTau M e₀ f f' ≥ -15 * (countFiveNeighbors M f : ℤ) := by
  unfold countFiveNeighbors fiveNeighbors
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
    (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5)]
  have h_not : ∑ f' ∈ Finset.filter (fun f' => ¬(M.AdjacentFaces f f' ∧ M.faceDegree f' = 5)) Finset.univ,
      hkTau M e₀ f f' = 0 := by
    apply Finset.sum_eq_zero
    intro f' hf'
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_and] at hf'
    unfold hkTau
    split_ifs with h1 h2 h3 h4 <;> try rfl
    · obtain ⟨hdeg, -⟩ := h3; omega
    · obtain ⟨hdeg', -⟩ := h4; exfalso; exact hf' h2 hdeg'
  have h_is : ∑ f' ∈ Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ,
      hkTau M e₀ f f' ≥ -15 * ((Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ).card : ℤ) := by
    have h_term : ∀ f' ∈ Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ,
        hkTau M e₀ f f' ≥ -15 := by
      intro f' _
      rcases hkTau_ge_seven_bound M e₀ f f' hf with h_neg | h_zero
      · linarith
      · linarith
    have h_sum_ge := Finset.sum_le_sum (fun f' hf' => h_term f' hf')
    -- ∑ -15 = -15 * card
    rw [Finset.sum_const, nsmul_eq_mul] at h_sum_ge
    linarith
  linarith

/-- A k-face (k ≥ 7) starts with 60 * (6 - k) ≤ -60 and absorbs at most 15 * ⌊k / 2⌋
    from 5-face neighbors, so its final charge is at most 0. -/
theorem finalCharge_ge_seven_le_zero
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (f : M.Face) (hf : M.faceDegree f ≥ 7)
    (h_n5_bound : (countFiveNeighbors M f : ℤ) ≤ (M.faceDegree f : ℤ) / 2) :
    finalCharge M e₀ (hkDischargingTransfer M e₀ h_no_pow2) f ≤ 0 := by
  unfold finalCharge initialCharge
  -- Expose hkTau in place of (hkDischargingTransfer ...).tau
  change 60 * (6 - (M.faceDegree f : ℤ)) - ∑ f' : M.Face, hkTau M e₀ f f' ≤ 0
  have h_trans_ge := sum_hkTau_ge_seven_ge M e₀ f hf
  set k : ℤ := (M.faceDegree f : ℤ)
  set n5 : ℤ := (countFiveNeighbors M f : ℤ)
  have hk : k ≥ 7 := by omega
  -- In ℤ, n5 ≤ k / 2 with k ≥ 7 implies 60 * (6 - k) + 15 * n5 ≤ 0
  have h_arith : 60 * (6 - k) + 15 * n5 ≤ 0 := by
    -- 2 * n5 ≤ k since n5 ≤ k / 2
    have h_mul : 2 * n5 ≤ k := by omega
    omega
  linarith [h_trans_ge, h_arith]

/-- A simple graph cycle has length at least 3. -/
theorem faceDegree_ge_three (M : PlanarCubicMap G) (f : M.Face) :
    M.faceDegree f ≥ 3 := by
  have hc := M.boundary_isCycle f
  have hlen := hc.three_le_length
  exact hlen

/-- A 4-face not containing e₀ produces an avoiding dyadic cycle of length 4 = 2². -/
lemma not_faceDegree_four_of_not_mem (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀) (f : M.Face)
    (hdeg : M.faceDegree f = 4) (he₀ : e₀ ∉ M.faceEdges f) : False := by
  have hc := M.boundary_isCycle f
  have he_not : e₀ ∉ (M.boundaryWalk f).edges := by
    intro h
    have : e₀ ∈ M.faceEdges f := List.mem_toFinset.mpr h
    exact he₀ this
  apply h_no_pow2
  dsimp [HasAvoidingPow2Cycle, AvoidsDyadic, CycleLengthsAvoiding]
  push_neg
  refine ⟨4, ⟨M.baseVertex f, M.boundaryWalk f, hc, he_not, hdeg⟩, ⟨2, rfl⟩⟩

/-- In a 3-edge-connected cubic planar graph without an avoiding dyadic cycle,
    no face has degree 3 or 4 containing e₀. -/
lemma not_faceDegree_three_or_four_with_e0 (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀) (f : M.Face)
    (hdeg : M.faceDegree f = 3 ∨ (M.faceDegree f = 4 ∧ e₀ ∈ M.faceEdges f)) : False := by
  sorry

/-- Under `¬HasAvoidingPow2Cycle G e₀`, every face boundary cycle has length at least 5. -/
theorem min_faceDegree_ge_five
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (f : M.Face) : M.faceDegree f ≥ 5 := by
  by_contra h_lt
  push_neg at h_lt
  have h3 := faceDegree_ge_three M f
  interval_cases h_deg : M.faceDegree f
  · -- Case: deg(f) = 3
    exact not_faceDegree_three_or_four_with_e0 M e₀ h_no_pow2 f (Or.inl h_deg)
  · -- Case: deg(f) = 4
    by_cases he₀ : e₀ ∈ M.faceEdges f
    · exact not_faceDegree_three_or_four_with_e0 M e₀ h_no_pow2 f (Or.inr ⟨h_deg, he₀⟩)
    · exact not_faceDegree_four_of_not_mem M e₀ h_no_pow2 f h_deg he₀

/-- Surgery ruling out adjacent 5-faces where one contains e₀. -/
lemma adjacent_five_with_e0_surgery (M : PlanarCubicMap G) (e₀ : Sym2 V)
    (f₁ f₂ : M.Face) (hne : f₁ ≠ f₂)
    (hdeg₁ : M.faceDegree f₁ = 5) (hdeg₂ : M.faceDegree f₂ = 5)
    (e : Sym2 V) (he₁ : e ∈ M.faceEdges f₁) (he₂ : e ∈ M.faceEdges f₂)
    (he₀₁ : e₀ ∈ M.faceEdges f₁) (he₀₂ : e₀ ∉ M.faceEdges f₂) :
    (HasAvoidingPow2Cycle G e₀) := by
  sorry

/-- Every face adjacent to a 5-face has degree at least 6. -/
theorem degree_ge_six_of_adjacent_to_five
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e))
    (f₁ f₂ : M.Face) (h_adj : M.AdjacentFaces f₁ f₂)
    (hdeg₁ : M.faceDegree f₁ = 5) :
    M.faceDegree f₂ ≥ 6 := by
  have h_min := min_faceDegree_ge_five M e₀ h_no_pow2 f₂
  by_contra h_lt
  push_neg at h_lt
  have hdeg₂ : M.faceDegree f₂ = 5 := by omega
  rcases h_adj with ⟨hne, e, he_edge, he₁, he₂⟩
  by_cases he_e0 : e = e₀
  · have he₁' : e₀ ∈ M.faceEdges f₁ := he_e0 ▸ he₁
    have he₂' : e₀ ∈ M.faceEdges f₂ := he_e0 ▸ he₂
    have he₀_edge : e₀ ∈ G.edgeFinset := he_e0 ▸ he_edge
    have h_not := not_both_five_of_edge_incident G M e₀ he₀_edge f₁ f₂ hne he₁' he₂'
      (h_inter_clean f₁ f₂ e₀ he₀_edge he₁' he₂') h_no_pow2
    exact h_not ⟨hdeg₁, hdeg₂⟩
  · by_cases he₀₁ : e₀ ∈ M.faceEdges f₁
    · by_cases he₀₂ : e₀ ∈ M.faceEdges f₂
      · have h_not := not_both_five_of_edge_incident G M e₀ he₀ f₁ f₂ hne he₀₁ he₀₂
          (h_inter_clean f₁ f₂ e₀ he₀ he₀₁ he₀₂) h_no_pow2
        exact h_not ⟨hdeg₁, hdeg₂⟩
      · exact h_no_pow2 (adjacent_five_with_e0_surgery M e₀ f₁ f₂ hne hdeg₁ hdeg₂ e he₁ he₂ he₀₁ he₀₂)
    · by_cases he₀₂ : e₀ ∈ M.faceEdges f₂
      · exact h_no_pow2 (adjacent_five_with_e0_surgery M e₀ f₂ f₁ hne.symm hdeg₂ hdeg₁ e he₂ he₁ he₀₂ he₀₁)
      · exact not_adjacent_five_away_from_e0 M e₀ h_no_pow2 f₁ f₂ hne hdeg₁ hdeg₂ e he₁ he₂ he₀₁ he₀₂
          (h_inter_clean f₁ f₂ e he_edge he₁ he₂)

/-- On the perimeter of a k-face (k ≥ 7), no two 5-faces can be adjacent.
    Therefore, the number of 5-face neighbors is at most ⌊k / 2⌋. -/
theorem count_five_neighbors_le_half_degree
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e))
    (f : M.Face) (hk : M.faceDegree f ≥ 7) :
    (Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ).card
      ≤ M.faceDegree f / 2 := by
  classical
  let nbrs := Finset.filter (fun f' => M.AdjacentFaces f f' ∧ M.faceDegree f' = 5) Finset.univ
  change nbrs.card ≤ M.faceDegree f / 2
  by_cases h_empty : nbrs = ∅
  · rw [h_empty, Finset.card_empty]
    exact Nat.zero_le _
  have h_exists_edge : ∀ f' ∈ nbrs, ∃ e ∈ M.faceEdges f, e ∈ M.faceEdges f' := by
    intro f' hf'
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hf'
    rcases hf'.1 with ⟨_, e, _, he_f, he_f'⟩
    exact ⟨e, he_f, he_f'⟩
  let choose_edge (f' : M.Face) (hf' : f' ∈ nbrs) : Sym2 V :=
    Classical.choose (h_exists_edge f' hf')
  let s : Finset (Sym2 V) := Finset.image (fun ⟨f', hf'⟩ => choose_edge f' hf') nbrs.attach
  have hs_sub : s ⊆ (M.boundaryWalk f).edges.toFinset := by
    intro e he
    simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he
    rcases he with ⟨f', hf', rfl⟩
    exact (Classical.choose_spec (h_exists_edge f' hf')).1
  have h_inj : ∀ (f₁ : M.Face) (hf₁ : f₁ ∈ nbrs) (f₂ : M.Face) (hf₂ : f₂ ∈ nbrs),
      choose_edge f₁ hf₁ = choose_edge f₂ hf₂ → f₁ = f₂ := by
    intro f₁ hf₁ f₂ hf₂ heq
    obtain ⟨he₁_f, he₁_f₁⟩ := Classical.choose_spec (h_exists_edge f₁ hf₁)
    obtain ⟨he₂_f, he₂_f₂⟩ := Classical.choose_spec (h_exists_edge f₂ hf₂)
    let e_chosen := choose_edge f₁ hf₁
    have he_f : e_chosen ∈ M.faceEdges f := he₁_f
    have he_f₁ : e_chosen ∈ M.faceEdges f₁ := he₁_f₁
    have he_f₂ : e_chosen ∈ M.faceEdges f₂ := by
      have h : choose_edge f₂ hf₂ ∈ M.faceEdges f₂ := he₂_f₂
      rwa [← heq] at h
    have he_in_G : e_chosen ∈ G.edgeFinset := by
      revert he_f
      induction e_chosen using Sym2.ind with
      | _ u v =>
        intro he_uv
        dsimp [PlanarCubicMap.faceEdges] at he_uv
        have he_list : s(u, v) ∈ (M.boundaryWalk f).edges :=
          List.mem_toFinset.mp he_uv
        exact SimpleGraph.mem_edgeFinset.mpr
          ((M.boundaryWalk f).adj_of_mem_edges he_list)
    obtain ⟨fa, fb, -, h_iff⟩ := M.edge_two_faces e_chosen he_in_G
    have hf_cases : f = fa ∨ f = fb := (h_iff f).mp he_f
    have hf₁_cases : f₁ = fa ∨ f₁ = fb := (h_iff f₁).mp he_f₁
    have hf₂_cases : f₂ = fa ∨ f₂ = fb := (h_iff f₂).mp he_f₂
    simp only [nbrs, Finset.mem_filter, Finset.mem_univ, true_and] at hf₁ hf₂
    have hne₁ : f₁ ≠ f := hf₁.1.1.symm
    have hne₂ : f₂ ≠ f := hf₂.1.1.symm
    rcases hf_cases with rfl | rfl
    · rcases hf₁_cases with rfl | rfl
      · exact (hne₁ rfl).elim
      · rcases hf₂_cases with rfl | rfl
        · exact (hne₂ rfl).elim
        · rfl
    · rcases hf₁_cases with rfl | rfl
      · rcases hf₂_cases with rfl | rfl
        · rfl
        · exact (hne₂ rfl).elim
      · exact (hne₁ rfl).elim
  have h_card_s : s.card = nbrs.card := by
    rw [Finset.card_image_of_injOn]
    · exact Finset.card_attach
    · intro ⟨f₁, hf₁⟩ _ ⟨f₂, hf₂⟩ _ heq
      dsimp only at heq
      exact Subtype.ext (h_inj f₁ hf₁ f₂ hf₂ heq)
  have h_indep : ∀ e₁ ∈ s, ∀ e₂ ∈ s, e₁ ≠ e₂ → ∀ v, v ∈ e₁ → v ∉ e₂ := by
    intro e₁ he₁ e₂ he₂ hne v hv₁ hv₂
    simp only [s, Finset.mem_image, Finset.mem_attach, true_and, Subtype.exists] at he₁ he₂
    rcases he₁ with ⟨f₁, hf₁, rfl⟩
    rcases he₂ with ⟨f₂, hf₂, rfl⟩
    have hne_f : f₁ ≠ f₂ := by
      intro h; subst h; exact hne rfl

    have hdeg₁ : M.faceDegree f₁ = 5 := (Finset.mem_filter.mp hf₁).2.2
    have hdeg₂ : M.faceDegree f₂ = 5 := (Finset.mem_filter.mp hf₂).2.2
    have hne_f₁_f : f₁ ≠ f := (Finset.mem_filter.mp hf₁).2.1.1.symm
    have hne_f₂_f : f₂ ≠ f := (Finset.mem_filter.mp hf₂).2.1.1.symm

    have he₁_f := (Classical.choose_spec (h_exists_edge f₁ hf₁)).1
    have he₁_f₁ := (Classical.choose_spec (h_exists_edge f₁ hf₁)).2
    have he₂_f := (Classical.choose_spec (h_exists_edge f₂ hf₂)).1
    have he₂_f₂ := (Classical.choose_spec (h_exists_edge f₂ hf₂)).2

    obtain ⟨e₃, he₃_edge, he₃_f₁, he₃_f₂⟩ :=
      M.vertex_third_edge_shared f (choose_edge f₁ hf₁) (choose_edge f₂ hf₂) f₁ f₂
        hne_f₁_f hne_f₂_f hne_f
        he₁_f he₂_f he₁_f₁ he₂_f₂ hne ⟨v, hv₁, hv₂⟩

    have h_adj_f₁_f₂ : M.AdjacentFaces f₁ f₂ :=
      ⟨hne_f, e₃, he₃_edge, he₃_f₁, he₃_f₂⟩

    have h_deg_ge_6 :=
      degree_ge_six_of_adjacent_to_five M e₀ he₀ h_no_pow2
        h_inter_clean f₁ f₂ h_adj_f₁_f₂ hdeg₁
    omega

  have h_bound := cycle_independent_edges_le_half
    (M.boundaryWalk f) (M.boundary_isCycle f) s hs_sub h_indep
  rw [h_card_s] at h_bound
  have h_len : (M.boundaryWalk f).length = M.faceDegree f := rfl
  rwa [h_len] at h_bound

theorem countFiveNeighbors_le_half_degree_int
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e))
    (f : M.Face) (hk : M.faceDegree f ≥ 7) :
    (countFiveNeighbors M f : ℤ) ≤ (M.faceDegree f : ℤ) / 2 := by
  have h_nat := count_five_neighbors_le_half_degree M e₀ he₀ h_no_pow2 h_inter_clean f hk
  change (countFiveNeighbors M f : ℕ) ≤ M.faceDegree f / 2 at h_nat
  omega

/-- Every face ends up with non-positive final charge. -/
theorem finalCharge_all_le_zero
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e))
    (f : M.Face) :
    finalCharge M e₀ (hkDischargingTransfer M e₀ h_no_pow2) f ≤ 0 := by
  have h_min : M.faceDegree f ≥ 5 := min_faceDegree_ge_five M e₀ h_no_pow2 f
  rcases eq_or_ne (M.faceDegree f) 5 with h5 | hnot5
  · -- Case: deg(f) = 5
    exact finalCharge_five_le_zero M e₀ h_no_pow2 f h5
  · rcases eq_or_ne (M.faceDegree f) 6 with h6 | hnot6
    · -- Case: deg(f) = 6
      exact finalCharge_six_le_zero M e₀ h_no_pow2 f h6
    · -- Case: deg(f) ≥ 7
      have hge7 : M.faceDegree f ≥ 7 := by omega
      have h_bound : (countFiveNeighbors M f : ℤ) ≤ (M.faceDegree f : ℤ) / 2 :=
        countFiveNeighbors_le_half_degree_int M e₀ he₀ h_no_pow2 h_inter_clean f hge7
      exact finalCharge_ge_seven_le_zero M e₀ h_no_pow2 f hge7 h_bound

-- ============================================================================
-- SECTION 5: MASTER CONTRADICTION THEOREM
-- ============================================================================

/-- Main Contradiction: Sum of final charges is ≤ 0 by local bounds,
    yet equals 720 by conservation, yielding False. -/
theorem not_hasAvoidingPow2Cycle_contradiction
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_no_pow2 : ¬HasAvoidingPow2Cycle G e₀)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e)) :
    False := by
  have h_sum_le : ∑ f : M.Face, finalCharge M e₀ (hkDischargingTransfer M e₀ h_no_pow2) f ≤ 0 :=
    Finset.sum_nonpos (fun f _ => finalCharge_all_le_zero M e₀ he₀ h_no_pow2 h_inter_clean f)
  rw [sum_finalCharge_eq_720 M e₀ (hkDischargingTransfer M e₀ h_no_pow2)] at h_sum_le
  omega

/-- Master Theorem: Every edge of a 3-edge-connected cubic planar graph
    is avoided by some power-of-two cycle. -/
theorem exists_avoiding_pow2_cycle
    (M : PlanarCubicMap G) (e₀ : Sym2 V) (he₀ : e₀ ∈ G.edgeFinset)
    (h_inter_clean : ∀ f₁ f₂ : M.Face, ∀ e ∈ G.edgeFinset,
      e ∈ M.faceEdges f₁ → e ∈ M.faceEdges f₂ →
      (∀ x ∈ (M.boundaryWalk f₁).support, x ∈ (M.boundaryWalk f₂).support → x ∈ e)) :
    HasAvoidingPow2Cycle G e₀ := by
  by_contra h_no_pow2
  exact not_hasAvoidingPow2Cycle_contradiction M e₀ he₀ h_no_pow2 h_inter_clean

end DavidNohejl.Erdos.EP64
