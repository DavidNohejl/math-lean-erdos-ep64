module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open SimpleGraph

universe u

open scoped Classical

-- =====================================================================
-- 0. GENERAL CARDINALITY HELPERS
-- =====================================================================

section Helpers

variable {α β : Type*} [Fintype α] [Fintype β]

/-- Transfer equality of `.deg` (`Set.ncard`) across a `Fintype.card` equality. -/
lemma deg_eq_of_card_eq {α β : Type*} [Fintype α] [Fintype β]
    (s : Set α) (t : Set β) (h : Fintype.card s = Fintype.card t) :
    s.ncard = t.ncard := by
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card]
  exact h

end Helpers

-- =====================================================================
-- 1. GADGET DEFINITIONS
-- =====================================================================

section GraphBoundedness

variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V)

/-- A two-attachment gadget: a vertex set `s` containing two distinct ports
    `p, q`, such that within the *induced* subgraph `G.induce s`, `p`
    and `q` have internal degree 2, every other vertex of `s` has internal
    degree 3, and no vertex of `s` other than `p, q` has any `G`-neighbor outside `s`. -/
public structure TwoAttachmentGadget where
  s : Set V
  p : V
  q : V
  hp_mem : p ∈ s
  hq_mem : q ∈ s
  h_ne : p ≠ q
  h_proper : s ≠ Set.univ
  h_deg_p : (G.induce s).deg ⟨p, hp_mem⟩ = 2
  h_deg_q : (G.induce s).deg ⟨q, hq_mem⟩ = 2
  h_deg_rest : ∀ v : s, (v : V) ≠ p → (v : V) ≠ q → (G.induce s).deg v = 3
  h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ s
  h_size : 2 * Nat.card ↥s ≤ Nat.card V + 2

/-- The gadget shape as a subgraph: exactly two attachments of internal degree 2,
    everything else inside the subgraph has internal degree 3. -/
public structure IsTwoAttachmentGadget (H : G.Subgraph) (p q : V) : Prop where
  hp_in      : p ∈ H.verts
  hq_in      : q ∈ H.verts
  h_ne       : p ≠ q
  h_deg_p    : (H.neighborSet p).ncard = 2
  h_deg_q    : (H.neighborSet q).ncard = 2
  h_deg_rest : ∀ v ∈ H.verts, v ≠ p → v ≠ q → (H.neighborSet v).ncard = 3

/-- A physical sequence of two-attachment gadgets embedded along a cycle. -/
public structure EmbeddedGadgetChain (p q : V) where
  N : ℕ
  P : ℕ
  a : ℕ
  b : ℕ
  C_min : ℕ
  C_max : ℕ

  h_pos : a > 0
  h_min_def : C_min = N * a + P
  h_max_def : C_max = N * b + P

  cut_vertices : List V
  h_len : cut_vertices.length = N + 1
  h_start : cut_vertices.head? = some p
  h_end : cut_vertices.getLast? = some q

  gadgets : ℕ → G.Subgraph
  h_gadgets : ∀ (i : ℕ) (hi : i < N),
    IsTwoAttachmentGadget G (gadgets i)
      (cut_vertices.get ⟨i, by rw [h_len]; omega⟩)
      (cut_vertices.get ⟨i + 1, by rw [h_len]; omega⟩)

  IsMaximal : Prop

end GraphBoundedness


-- =====================================================================
-- 2. GADGET SYMMETRY & EXTERNAL DEGREES
-- =====================================================================

section Gadget

variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V)

/-- Swap the roles of ports `p` and `q`. -/
public abbrev TwoAttachmentGadget.symm (E : TwoAttachmentGadget G) : TwoAttachmentGadget G where
  s := E.s
  p := E.q
  q := E.p
  hp_mem := E.hq_mem
  hq_mem := E.hp_mem
  h_ne := E.h_ne.symm
  h_proper := E.h_proper
  h_deg_p := E.h_deg_q
  h_deg_q := E.h_deg_p
  h_deg_rest v hvq hvp := E.h_deg_rest v hvp hvq
  h_sealed v hv hvq hvp := E.h_sealed v hv hvp hvq
  h_size := E.h_size

omit [Fintype V] in
@[simp]
public lemma TwoAttachmentGadget.symm_symm (E : TwoAttachmentGadget G) : E.symm.symm = E := by
  cases E; rfl

/-- The number of `G`-edges leaving the gadget at port `p`. -/
@[reducible]
public noncomputable def TwoAttachmentGadget.extP (E : TwoAttachmentGadget G) : ℕ :=
  G.deg E.p - 2

/-- The number of `G`-edges leaving the gadget at port `q`. -/
@[reducible]
 public noncomputable def TwoAttachmentGadget.extQ (E : TwoAttachmentGadget G) : ℕ :=
  G.deg E.q - 2

omit [Fintype V] in
@[simp]
public lemma TwoAttachmentGadget.extQ_eq_symm_extP (E : TwoAttachmentGadget G) :
    E.extQ G = E.symm.extP G := by rfl

public lemma TwoAttachmentGadget.extP_eq_one
    (E : TwoAttachmentGadget G) (h_min : IsCubicMinimalCounterExample G) :
    E.extP G = 1 := by
  unfold TwoAttachmentGadget.extP
  have := h_min.deg_eq E.p
  omega

public lemma TwoAttachmentGadget.extQ_eq_one
    (E : TwoAttachmentGadget G) (h_min : IsCubicMinimalCounterExample G) :
    E.extQ G = 1 := by
  rw [E.extQ_eq_symm_extP]
  exact E.symm.extP_eq_one G h_min

public lemma extP_card (E : TwoAttachmentGadget G) :
    Fintype.card {w : G.neighborSet E.p // w.val ∉ E.s} = E.extP G := by
  rw [TwoAttachmentGadget.extP, SimpleGraph.deg]
  let InNeighbors := (G.induce E.s).neighborSet ⟨E.p, E.hp_mem⟩
  let ExtNeighbors := {w : G.neighborSet E.p // w.val ∉ E.s}

  let e_fun : InNeighbors ⊕ ExtNeighbors → G.neighborSet E.p := fun x =>
    match x with
    | Sum.inl w_in => ⟨w_in.val.val, w_in.property⟩
    | Sum.inr w_out => w_out.val

  have h_surj : Function.Surjective e_fun := by
    intro w
    by_cases h_in : w.val ∈ E.s
    · exact ⟨Sum.inl ⟨⟨w.val, h_in⟩, w.property⟩, Subtype.ext rfl⟩
    · exact ⟨Sum.inr ⟨w, h_in⟩, Subtype.ext rfl⟩

  have h_inj : Function.Injective e_fun := by
    intro a b h_eq
    have h_val : (e_fun a).val = (e_fun b).val := congrArg Subtype.val h_eq
    cases a <;> cases b
    · apply congrArg Sum.inl; ext; exact h_val
    · rename_i w_in w_out; exact False.elim (w_out.property (h_val ▸ w_in.val.property))
    · rename_i w_out w_in; exact False.elim (w_out.property (h_val.symm ▸ w_in.val.property))
    · apply congrArg Sum.inr; ext; exact h_val

  have h_card_eq := Fintype.card_congr (Equiv.ofBijective e_fun ⟨h_inj, h_surj⟩)
  rw [Fintype.card_sum] at h_card_eq

  have h_in_card : Fintype.card InNeighbors = 2 := by
    have h_deg := E.h_deg_p
    dsimp [SimpleGraph.deg] at h_deg
    rw [Set.ncard_eq_toFinset_card', Set.toFinset_card] at h_deg
    exact h_deg

  rw [h_in_card] at h_card_eq
  rw [Set.ncard_eq_toFinset_card', Set.toFinset_card, ← h_card_eq]
  exact (Nat.add_sub_cancel_left 2 _).symm

/-- When `extP = 1`, port `p` has a unique neighbor outside the gadget `s`. -/
public lemma TwoAttachmentGadget.exists_unique_ext_neighbor_p
    (E : TwoAttachmentGadget G) (h_extP : E.extP G = 1) :
    ∃ (u_p : V), G.Adj E.p u_p ∧ u_p ∉ E.s ∧
      ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p := by
  have h_card : Fintype.card {w : G.neighborSet E.p // w.val ∉ E.s} = 1 := by
    rw [extP_card G E, h_extP]
  obtain ⟨⟨⟨u_p, hu_adj⟩, hu_notin⟩, hu_uniq⟩ := Fintype.card_eq_one_iff.mp h_card
  refine ⟨u_p, hu_adj, hu_notin, ?_⟩
  intro w hw_adj hw_notin
  have hw_mem := hu_uniq ⟨⟨w, hw_adj⟩, hw_notin⟩
  exact congrArg (Subtype.val ∘ Subtype.val) hw_mem

/-- When `extQ G = 1`, port `q` has exactly one neighbor outside gadget set `s`. -/
public lemma TwoAttachmentGadget.exists_unique_ext_neighbor_q
    (E : TwoAttachmentGadget G) (h_extQ : E.extQ G = 1) :
    ∃ u_q, G.Adj E.q u_q ∧ u_q ∉ E.s ∧ ∀ (w : V), G.Adj E.q w → w ∉ E.s → w = u_q :=
  TwoAttachmentGadget.exists_unique_ext_neighbor_p G E.symm h_extQ


-- =====================================================================
-- 3. DOUBLE-SUPPRESSION REDUCED GRAPH G'_{PQ}
-- =====================================================================

/-- Vertices outside gadget `s`. -/
@[expose]
public def TwoAttachmentGadget.RemainderPQ (E : TwoAttachmentGadget G) : Set V :=
  E.sᶜ

/-- The double-suppression reduced graph G'_{PQ}: deletes entire set `s`
    and places a synthetic edge between `u_p` and `u_q`. -/
@[expose]
public def TwoAttachmentGadget.reducedGraphPQ {G : SimpleGraph V} (E : TwoAttachmentGadget G)
    (u_p u_q : V) (_hu_p : u_p ∉ E.s) (_hu_q : u_q ∉ E.s) (h_ne : u_p ≠ u_q) :
    SimpleGraph E.RemainderPQ where
  Adj u v :=
    G.Adj u.1 v.1 ∨ (u.1 = u_p ∧ v.1 = u_q) ∨ (u.1 = u_q ∧ v.1 = u_p)
  symm := ⟨by
    rintro u v (h | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    rintro u (h_adj | ⟨h1, h2⟩ | ⟨h1, h2⟩)
    · exact G.loopless.irrefl u.1 h_adj
    · exact h_ne (h1.symm.trans h2)
    · exact h_ne (h2.symm.trans h1)⟩

omit [Fintype V] in
public lemma TwoAttachmentGadget.mem_pq_of_adj_not_mem_s
    (E : TwoAttachmentGadget G) {u v : V}
    (hu : u ∉ E.s) (hv : v ∈ E.s) (hadj : G.Adj u v) :
    v = E.p ∨ v = E.q := by
  by_contra h_not_pq
  push Not at h_not_pq
  exact hu (E.h_sealed v hv h_not_pq.1 h_not_pq.2 u hadj.symm)

/-- In G'_{PQ}, the degree of u_p is identical to its degree in G. -/
lemma TwoAttachmentGadget.reducedGraphPQ_deg_up
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_adj : G.Adj E.p u_p) (hu_p_notin : u_p ∉ E.s)
    (_hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q) :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).deg ⟨u_p, hu_p_notin⟩ = G.deg u_p := by
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
  let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩
  have h_synth : G'.Adj node_up node_uq := Or.inr (Or.inl ⟨rfl, rfl⟩)

  have e_split := Equiv.sumCompl (fun x : G'.neighborSet node_up => x.1 = node_uq)
  have h_left : Fintype.card {x : G'.neighborSet node_up // x.1 = node_uq} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨node_uq, h_synth⟩, rfl⟩, fun ⟨⟨x, hx⟩, hxu⟩ => Subtype.ext (Subtype.ext hxu)⟩

  have e_right : {x : G'.neighborSet node_up // x.1 ≠ node_uq} ≃ {w : G.neighborSet u_p // w.val ≠ E.p} := by
    let to_fun : {x : G'.neighborSet node_up // x.1 ≠ node_uq} → {w : G.neighborSet u_p // w.val ≠ E.p} :=
      fun x =>
        let w_nbr := x.1
        let hne := x.2
        let w : E.RemainderPQ := w_nbr.1
        have hadj : G.Adj u_p w.val := by
          have hw_adj := w_nbr.2
          dsimp [G', TwoAttachmentGadget.reducedGraphPQ] at hw_adj
          rcases hw_adj with h_orig | ⟨-, h2⟩ | ⟨h1, -⟩
          · exact h_orig
          · exact absurd (Subtype.ext h2) hne
          · exact absurd h1 h_ne
        have hne_p : w.val ≠ E.p := fun hp => w.property (hp ▸ E.hp_mem)
        ⟨⟨w.val, hadj⟩, hne_p⟩

    let inv_fun : {w : G.neighborSet u_p // w.val ≠ E.p} → {x : G'.neighborSet node_up // x.1 ≠ node_uq} :=
      fun ⟨⟨w, hadj⟩, hne_p⟩ =>
        have hw_notin : w ∉ E.s := fun hw_s => by
          rcases E.mem_pq_of_adj_not_mem_s G hu_p_notin hw_s hadj with rfl | rfl
          · exact hne_p rfl
          · exact h_ne (hu_q_uniq u_p hadj.symm hu_p_notin)
        have hne_uq : (⟨w, hw_notin⟩ : E.RemainderPQ) ≠ node_uq := by
          intro h_eq
          have hw_eq : w = u_q := congrArg Subtype.val h_eq
          exact h_no_chord (hw_eq ▸ hadj)
        ⟨⟨⟨w, hw_notin⟩, Or.inl hadj⟩, hne_uq⟩

    refine ⟨to_fun, inv_fun, ?_, ?_⟩
    · rintro ⟨⟨w, hw_adj⟩, hne⟩
      apply Subtype.ext; apply Subtype.ext; rfl
    · rintro ⟨⟨w, hadj⟩, hne_p⟩
      apply Subtype.ext; apply Subtype.ext; rfl

  have e_split_G := Equiv.sumCompl (fun w : G.neighborSet u_p => w.1 = E.p)
  have h1 : Fintype.card {w : G.neighborSet u_p // w.1 = E.p} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨E.p, hu_p_adj.symm⟩, rfl⟩, fun ⟨⟨w, hw⟩, hw_eq⟩ => Subtype.ext (Subtype.ext hw_eq)⟩

  change (G'.neighborSet node_up).ncard = (G.neighborSet u_p).ncard
  exact deg_eq_of_card_eq _ _ (by
    calc Fintype.card (G'.neighborSet node_up)
        = Fintype.card {x : G'.neighborSet node_up // x.1 = node_uq} +
          Fintype.card {x : G'.neighborSet node_up // x.1 ≠ node_uq} := by
          rw [← Fintype.card_sum]; exact (Fintype.card_congr e_split).symm
      _ = Fintype.card {w : G.neighborSet u_p // w.1 = E.p} +
          Fintype.card {w : G.neighborSet u_p // w.1 ≠ E.p} := by
          rw [h_left, h1, Fintype.card_congr e_right]
      _ = Fintype.card (G.neighborSet u_p) := by
          rw [← Fintype.card_sum]; exact Fintype.card_congr e_split_G)

/-- In G'_{PQ}, the degree of u_q is identical to its degree in G (derived by gadget symmetry). -/
lemma TwoAttachmentGadget.reducedGraphPQ_deg_uq
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_adj : G.Adj E.q u_q) (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q) :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).deg ⟨u_q, hu_q_notin⟩ = G.deg u_q := by
  have h_no_chord_symm : ¬ G.Adj u_q u_p := fun h => h_no_chord h.symm
  have h_iso : (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne) =
               (E.symm.reducedGraphPQ u_q u_p hu_q_notin hu_p_notin h_ne.symm) := by
    ext ⟨u, hu⟩ ⟨v, hv⟩
    dsimp [TwoAttachmentGadget.reducedGraphPQ]
    tauto
  rw [h_iso]
  exact E.symm.reducedGraphPQ_deg_up G u_q u_p hu_q_adj hu_q_notin hu_q_uniq hu_p_notin hu_p_uniq
    h_ne.symm h_no_chord_symm

/-- In G'_{PQ}, any vertex distinct from u_p and u_q preserves its exact degree in G. -/
lemma TwoAttachmentGadget.reducedGraphPQ_deg_mid
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q)
    (v : E.RemainderPQ) (h1 : (v : V) ≠ u_p) (h2 : (v : V) ≠ u_q) :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).deg v = G.deg (v : V) := by
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  have e_iso : G'.neighborSet v ≃ G.neighborSet (v : V) := by
    let to_fun : G'.neighborSet v → G.neighborSet (v : V) :=
      fun ⟨w, hw_adj⟩ =>
        have hadj : G.Adj (v : V) (w : V) := by
          rcases hw_adj with hadj | ⟨hv, -⟩ | ⟨hv, -⟩
          · exact hadj
          · exact (h1 hv).elim
          · exact (h2 hv).elim
        ⟨(w : V), hadj⟩
    let inv_fun : G.neighborSet (v : V) → G'.neighborSet v :=
      fun ⟨w, hadj⟩ =>
        have hw_not_s : w ∉ E.s := fun hw_s => by
          rcases TwoAttachmentGadget.mem_pq_of_adj_not_mem_s G E v.property hw_s hadj with rfl | rfl
          · exact h1 (hu_p_uniq (v : V) hadj.symm v.property)
          · exact h2 (hu_q_uniq (v : V) hadj.symm v.property)
        ⟨⟨w, hw_not_s⟩, Or.inl hadj⟩
    refine ⟨to_fun, inv_fun, ?_, ?_⟩
    · rintro ⟨w, hw⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · rintro ⟨w, hw⟩
      apply Subtype.ext
      rfl
  apply deg_eq_of_card_eq
  exact Fintype.card_congr e_iso

/-- Minimum degree of the double-suppressed graph is at least 3. -/
public lemma TwoAttachmentGadget.reducedGraphPQ_min_deg
    (E : TwoAttachmentGadget G) (h_min : IsMinimalCounterExample G)
    {u_p u_q : V}
    (hu_p_adj : G.Adj E.p u_p) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_adj : G.Adj E.q u_q) (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q) :
    MinDegreeThree (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne) := by
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  intro v
  by_cases h1 : (v : V) = u_p
  · have hv_eq : v = ⟨u_p, hu_p_notin⟩ := Subtype.ext h1
    rw [hv_eq, E.reducedGraphPQ_deg_up G u_p u_q hu_p_adj hu_p_notin hu_p_uniq hu_q_notin hu_q_uniq h_ne h_no_chord]
    exact h_min.1 u_p
  by_cases h2 : (v : V) = u_q
  · have hv_eq : v = ⟨u_q, hu_q_notin⟩ := Subtype.ext h2
    rw [hv_eq, E.reducedGraphPQ_deg_uq G u_p u_q hu_p_notin hu_p_uniq hu_q_adj hu_q_notin hu_q_uniq h_ne h_no_chord]
    exact h_min.1 u_q
  · rw [E.reducedGraphPQ_deg_mid G u_p u_q hu_p_notin hu_p_uniq hu_q_notin hu_q_uniq h_ne v h1 h2]
    exact h_min.1 (v : V)

public theorem TwoAttachmentGadget.remainderPQ_card_lt (E : TwoAttachmentGadget G) :
    Fintype.card E.RemainderPQ < Fintype.card V :=
  Fintype.card_subtype_lt (fun hp => hp E.hp_mem)


-- =====================================================================
-- 4. PATH EXTENSION ALONG GADGET PORTS
-- =====================================================================

omit [Fintype V] in
lemma TwoAttachmentGadget.walk_cons_isPath_of_not_mem
    {u v w : V} (h_adj : G.Adj u v) (p : G.Walk v w) (hp : p.IsPath) (hu : u ∉ p.support) :
    (SimpleGraph.Walk.cons h_adj p).IsPath := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [SimpleGraph.Walk.edges_cons, List.nodup_cons]
    exact ⟨fun h_mem => hu (Walk.mem_support_of_mem_edges h_mem (Sym2.mem_mk_left u v)), hp.edges_nodup⟩
  · rw [SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hu, hp.support_nodup⟩

omit [Fintype V] in
public lemma TwoAttachmentGadget.path_sandwich_ends
    (E : TwoAttachmentGadget G)
    {u_p u_q : V}
    (hu_p_adj : G.Adj E.p u_p) (hu_q_adj : G.Adj E.q u_q)
    (w : G.Walk u_p u_q) (hw_path : w.IsPath)
    (hw_supp : ∀ x ∈ w.support, x ∉ E.s)
    (hw_chordless : ∀ a ∈ w.support, ∀ b ∈ w.support,
      a ≠ b → G.Adj a b → s(a, b) ∈ w.edges) :
    ∃ (w_full : G.Walk E.p E.q),
      w_full.IsPath ∧
      (∀ x ∈ w_full.support, x ∉ E.s \ {E.p, E.q}) ∧
      w_full.length = w.length + 2 ∧
      (∀ a ∈ w_full.support, ∀ b ∈ w_full.support,
        a ∉ ({E.p, E.q} : Set V) → b ∉ ({E.p, E.q} : Set V) →
        a ≠ b → G.Adj a b → s(a, b) ∈ w_full.edges) := by
  have hp_notin_w : E.p ∉ w.support := fun hp => hw_supp E.p hp E.hp_mem
  have hq_notin_w : E.q ∉ w.support := fun hq => hw_supp E.q hq E.hq_mem
  have hw_p_path := TwoAttachmentGadget.walk_cons_isPath_of_not_mem G hu_p_adj w hw_path hp_notin_w

  let w_full : G.Walk E.p E.q := (Walk.cons hu_p_adj w).concat hu_q_adj.symm

  have hq_notin_cons : E.q ∉ (Walk.cons hu_p_adj w).support := by
    rw [Walk.support_cons, List.mem_cons]
    rintro (heq | hq_w)
    · exact E.h_ne.symm heq
    · exact hq_notin_w hq_w

  have hw_full_path : w_full.IsPath := by
    refine ⟨⟨?_⟩, ?_⟩
    · rw [Walk.edges_concat, List.nodup_concat]
      refine ⟨fun h_mem => hq_notin_cons (Walk.mem_support_of_mem_edges h_mem (Sym2.mem_mk_right u_q E.q)),
              hw_p_path.edges_nodup⟩
    · rw [Walk.support_concat, List.nodup_append]
      refine ⟨hw_p_path.support_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      rw [hy] at hxy
      rw [hxy] at hx
      exact hq_notin_cons hx

  refine ⟨w_full, hw_full_path, ?_, ?_, ?_⟩
  · intro x hx h_diff
    rw [Walk.support_concat, List.mem_append] at hx
    rcases hx with hx_cons | hx_q
    · rw [Walk.support_cons, List.mem_cons] at hx_cons
      rcases hx_cons with heq | hx_w
      · rw [heq] at h_diff
        exact h_diff.2 (Or.inl rfl)
      · exact hw_supp x hx_w h_diff.1
    · rw [List.mem_singleton] at hx_q
      rw [hx_q] at h_diff
      exact h_diff.2 (Or.inr rfl)
  · change ((Walk.cons hu_p_adj w).concat hu_q_adj.symm).length = w.length + 2
    rw [Walk.length_concat, Walk.length_cons]
  · intro a ha b hb ha_pq hb_pq hab hadj
    rw [Walk.support_concat, List.mem_append] at ha hb
    have get_supp : ∀ x, x ∈ (Walk.cons hu_p_adj w).support ∨ x ∈ [E.q] → x ∉ ({E.p, E.q} : Set V) → x ∈ w.support := by
      intro x hx hx_not
      rcases hx with h_cons | h_q
      · rw [Walk.support_cons, List.mem_cons] at h_cons
        rcases h_cons with heq | h_w
        · rw [heq] at hx_not
          exact (hx_not (Or.inl rfl)).elim
        · exact h_w
      · rw [List.mem_singleton] at h_q
        rw [h_q] at hx_not
        exact (hx_not (Or.inr rfl)).elim
    have ha_w := get_supp a ha ha_pq
    have hb_w := get_supp b hb hb_pq
    have h_e := hw_chordless a ha_w b hb_w hab hadj
    rw [Walk.edges_concat, List.concat_eq_append, List.mem_append]
    left
    rw [Walk.edges_cons, List.mem_cons]
    right
    exact h_e

end Gadget

end DavidNohejl.Erdos.EP64
