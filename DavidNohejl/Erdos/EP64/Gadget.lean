module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Walks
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

omit [Fintype V] in
lemma TwoAttachmentGadget.reducedGraphPQ_edgeSet_iff
    (E : TwoAttachmentGadget G) {u_p u_q : V} (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) (hne : u_p ≠ u_q)
    (e : Sym2 E.RemainderPQ) :
    e ∈ (E.reducedGraphPQ u_p u_q hup huq hne).edgeSet ↔
      e ∈ (G.induce E.RemainderPQ).edgeSet ∨ e = s(⟨u_p, hup⟩, ⟨u_q, huq⟩) := by
  induction e using Sym2.inductionOn with
  | hf a b =>
    simp only [SimpleGraph.mem_edgeSet, Sym2.eq_iff, Subtype.ext_iff]
    dsimp [TwoAttachmentGadget.reducedGraphPQ, SimpleGraph.induce]
    tauto

omit [Fintype V] in
/-- A cycle in reducedGraphPQ avoiding the synthetic edge lifts to a cycle in G. -/
public lemma TwoAttachmentGadget.reducedGraphPQ_lift_cycle
    (E : TwoAttachmentGadget G) {u_p u_q : V} (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) (hne : u_p ≠ u_q)
    {v : E.RemainderPQ} (C : (E.reducedGraphPQ u_p u_q hup huq hne).Walk v v) (hC : C.IsCycle)
    (hno : s(⟨u_p, hup⟩, ⟨u_q, huq⟩) ∉ C.edges) :
    C.length ∈ CycleLengths G := by
  have hsub : ∀ e ∈ C.edges, e ∈ (G.induce E.RemainderPQ).edgeSet := by
    intro e he
    have he_edge := C.edges_subset_edgeSet he
    rw [TwoAttachmentGadget.reducedGraphPQ_edgeSet_iff] at he_edge
    exact he_edge.resolve_right fun h => hno (h ▸ he)
  have hcyc : (C.transfer (G.induce E.RemainderPQ) hsub).IsCycle := hC.transfer hsub
  have hmem : (C.transfer (G.induce E.RemainderPQ) hsub).length ∈ CycleLengths (G.induce E.RemainderPQ) :=
    ⟨v, _, hcyc, rfl⟩
  rw [SimpleGraph.Walk.length_transfer] at hmem
  exact cycle_lengths_induce_subset G E.RemainderPQ hmem

/-- A cycle through the edge `ab` (based at `a`) yields an `a`–`b` path of length `L - 1`
that avoids the edge `ab`. -/
public lemma cycle_edge_path {α : Type*} {K : SimpleGraph α} {a b : α} (C : K.Walk a a)
    (hC : C.IsCycle) (hab : s(a, b) ∈ C.edges) :
    ∃ W : K.Walk a b, W.IsPath ∧ W.length + 1 = C.length ∧ s(a, b) ∉ W.edges := by
  cases C with
  | nil =>
    have := hC.three_le_length
    simp at this
  | cons h P =>
    rename_i x
    rw [SimpleGraph.Walk.cons_isCycle_iff] at hC
    obtain ⟨hPpath, hnot⟩ := hC
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hab
    rcases hab with hab | hab
    · -- first step of the cycle is the edge ab
      have hbx : b = x := Sym2.congr_right.mp hab
      subst hbx
      refine ⟨P.reverse, hPpath.reverse, by simp, ?_⟩
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      exact hnot
    · -- ab is the last edge of the cycle: reverse P and peel its first step
      have hxa : a ≠ x := h.ne
      generalize hR : P.reverse = R
      have hRpath : R.IsPath := hR ▸ hPpath.reverse
      have hRedges : s(a, b) ∈ R.edges := by
        rw [← hR, SimpleGraph.Walk.edges_reverse, List.mem_reverse]
        exact hab
      cases R with
      | nil => exact absurd rfl hxa
      | cons h' Q =>
        rename_i y
        rw [SimpleGraph.Walk.cons_isPath_iff] at hRpath
        obtain ⟨hQpath, haQ⟩ := hRpath
        rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at hRedges
        have hby : b = y := by
          rcases hRedges with hE | hE
          · exact Sym2.congr_right.mp hE
          · exact absurd (SimpleGraph.Walk.fst_mem_support_of_mem_edges Q hE) haQ
        subst hby
        refine ⟨SimpleGraph.Walk.cons h Q.reverse, ?_, ?_, ?_⟩
        · rw [SimpleGraph.Walk.cons_isPath_iff]
          refine ⟨hQpath.reverse, ?_⟩
          rw [SimpleGraph.Walk.support_reverse, List.mem_reverse]
          exact haQ
        · have hlen := congrArg SimpleGraph.Walk.length hR
          simp at hlen ⊢
          omega
        · rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
          rintro (hE | hE)
          · exact hnot (by
              have : b = x := Sym2.congr_right.mp hE
              exact this ▸ hab)
          · rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at hE
            exact haQ (SimpleGraph.Walk.fst_mem_support_of_mem_edges Q hE)

omit [Fintype V] in
/-- A cycle in reducedGraphPQ traversing the synthetic edge yields a chordless path
between u_p and u_q in `E.sᶜ`. -/
public lemma TwoAttachmentGadget.reducedGraphPQ_cycle_to_path
    (E : TwoAttachmentGadget G) {u_p u_q : V} (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) (hne : u_p ≠ u_q)
    {v : E.RemainderPQ} (C : (E.reducedGraphPQ u_p u_q hup huq hne).Walk v v) (hC : C.IsCycle)
    (hyes : s(⟨u_p, hup⟩, ⟨u_q, huq⟩) ∈ C.edges) :
    PathLenIn G (E.sᶜ) u_p u_q (C.length - 1) := by
  let a : E.RemainderPQ := ⟨u_p, hup⟩
  let b : E.RemainderPQ := ⟨u_q, huq⟩
  have ha : a ∈ C.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges C hyes
  have hC' : (C.rotate a ha).IsCycle := hC.rotate ha
  have hrot : (C.rotate a ha).edges.IsRotated C.edges := C.rotate_edges a ha
  have hyes' : s(a, b) ∈ (C.rotate a ha).edges := hrot.perm.mem_iff.mpr hyes
  obtain ⟨W, hW, hWlen, hWnot⟩ := cycle_edge_path (C.rotate a ha) hC' hyes'

  have hsub : ∀ e ∈ W.edges, e ∈ (G.induce E.RemainderPQ).edgeSet := by
    intro e he
    have he_edge := W.edges_subset_edgeSet he
    rw [TwoAttachmentGadget.reducedGraphPQ_edgeSet_iff] at he_edge
    exact he_edge.resolve_right fun h => hWnot (h ▸ he)

  let W' := W.transfer (G.induce E.RemainderPQ) hsub
  have hW' : W'.IsPath := hW.transfer hsub

  let φ : (G.induce E.RemainderPQ) →g G := {
    toFun := Subtype.val
    map_rel' := fun hadj => hadj
  }
  let W_G : G.Walk u_p u_q := W'.map φ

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
    have hrot_len : (C.rotate a ha).length = C.length := C.length_rotate a ha
    omega


omit [Fintype V] in
/-- Gluing an internal gadget path `w_int` to an external path `w_ext.reverse` forms a cycle,
provided `w_int` is strictly internal to `E.s`, `w_ext` avoids `E.s \ {p, q}`, and `w_ext`
has length at least 2. -/
public lemma TwoAttachmentGadget.isCycle_append_reverse
    {G : SimpleGraph V}(E : TwoAttachmentGadget G)
    {w_int : G.Walk E.p E.q} (hw_int_path : w_int.IsPath)
    (hw_int_supp : ∀ x ∈ w_int.support, x ∈ E.s)
    {w_ext : G.Walk E.p E.q} (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_ge_2 : 2 ≤ w_ext.length) :
    (w_int.append w_ext.reverse).IsCycle := by
  refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path hw_ext_path.reverse ?_ ?_
  · intro x hx_int hx_ext_rev
    have hx_int_supp' : x ∈ w_int.support := List.mem_of_mem_tail hx_int
    have hx_ext_rev_supp : x ∈ w_ext.reverse.support := List.mem_of_mem_tail hx_ext_rev
    have hx_ext_supp' : x ∈ w_ext.support := by
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev_supp
      exact List.mem_reverse.mp hx_ext_rev_supp
    have hx_s : x ∈ E.s := hw_int_supp x hx_int_supp'
    have hx_notin : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp'
    have hx_pq : x = E.p ∨ x = E.q := by
      by_contra h_not_pq
      exact hx_notin ⟨hx_s, h_not_pq⟩
    rcases hx_pq with rfl | rfl
    · have h_nodup := hw_int_path.support_nodup
      rw [← w_int.cons_tail_support] at h_nodup
      exact (List.nodup_cons.mp h_nodup).1 hx_int
    · have h_nodup := hw_ext_path.reverse.support_nodup
      rw [← w_ext.reverse.cons_tail_support] at h_nodup
      exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
  · rw [SimpleGraph.Walk.length_reverse]
    right
    omega

omit [Fintype V] in
/-- (ROUTINE) A `p`–`q` path in `S`, the two cut edges, and a `u_p`–`u_q` path in `Sᶜ`
glue to a cycle of length `ℓ + μ + 2`. -/
public lemma TwoAttachmentGadget.exists_crossing_cycle
    {G : SimpleGraph V} (E : TwoAttachmentGadget G) {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q)
    {w_in : G.Walk E.p E.q} {w_out : G.Walk u_p u_q}
    (h_in : w_in.IsPath) (h_in_supp : ∀ x ∈ w_in.support, x ∈ E.s)
    (h_out : w_out.IsPath) (h_out_supp : ∀ x ∈ w_out.support, x ∉ E.s) :
    ∃ C : G.Walk E.p E.p, C.IsCycle ∧ C.length = w_in.length + w_out.length + 2 := by
  let w_ext : G.Walk E.p E.q := (SimpleGraph.Walk.cons hp w_out).concat hq.symm
  have hlen : w_ext.length = w_out.length + 2 := by simp [w_ext]
  -- support = p :: (w_out.support ++ [q]); p, q ∉ w_out.support (they lie in E.s), p ≠ q
  have hp_notin : E.p ∉ w_out.support := fun h => h_out_supp _ h E.hp_mem
  have hq_notin : E.q ∉ w_out.support := fun h => h_out_supp _ h E.hq_mem
  have hsupp_eq : w_ext.support = E.p :: (w_out.support ++ [E.q]) := by
    simp [w_ext, SimpleGraph.Walk.support_concat]
  have hpath : w_ext.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hsupp_eq]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp [hp_notin, E.h_ne]
    · exact (List.perm_append_singleton E.q w_out.support).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hq_notin, h_out.support_nodup⟩)

  have hsupp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q} := by
    intro x hx hx'
    rw [hsupp_eq] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    obtain ⟨hxs, hxpq⟩ := hx'
    rcases hx with rfl | hx | rfl
    · exact hxpq (by simp)
    · exact h_out_supp x hx hxs
    · exact hxpq (by simp)
  exact ⟨_, E.isCycle_append_reverse h_in h_in_supp hpath hsupp (by omega),
    by simp [hlen]; omega⟩

/-- A dyadic cycle in the double-suppression reduced graph must use the synthetic edge,
yielding a path in `E.sᶜ` of length `2^k - 1` with `k ≠ j`. -/
public lemma TwoAttachmentGadget.exists_seed_T
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    {u_p u_q : V} (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q)
    (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (hp_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q)
    (j : ℕ) (hj : 2 ≤ j) (h_path_in : PathLenIn G E.s E.p E.q (2 ^ j - 1)) :
    ∃ k, 2 ≤ k ∧ k ≠ j ∧ PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1) ∧
      ¬ IsPowerOfTwo (2 ^ j + 2 ^ k) := by
  let G' := E.reducedGraphPQ u_p u_q hup huq h_ne
  have h_min_deg : MinDegreeThree G' :=
    E.reducedGraphPQ_min_deg G h_min.1 hp hup hp_uniq hq huq hu_q_uniq h_ne h_no_chord
  have h_card_lt : Fintype.card E.RemainderPQ < Fintype.card V :=
    E.remainderPQ_card_lt
  -- Minimality of G forces a dyadic cycle C in G'
  have h_not : ¬ AvoidsDyadic (CycleLengths G') :=
    h_min.1.2.2 E.RemainderPQ G' h_card_lt h_min_deg
  unfold AvoidsDyadic at h_not; push Not at h_not
  obtain ⟨L, ⟨v, C, hC, rfl⟩, ⟨k, hk⟩⟩ := h_not
  have hk_ge : 2 ≤ k := by
    have h3 := hC.three_le_length
    by_contra hlt; push Not at hlt
    interval_cases k <;> omega

  -- C must use the synthetic edge s(⟨u_p, _⟩, ⟨u_q, _⟩)
  -- 1. C must use the synthetic edge
  have h_synth : s((⟨u_p, hup⟩ : E.RemainderPQ), ⟨u_q, huq⟩) ∈ C.edges := by
    by_contra h_no
    have h_lift := E.reducedGraphPQ_lift_cycle G hup huq h_ne C hC h_no
    exact absurd ⟨k, hk⟩ (h_min.1.2.1 _ (hk ▸ h_lift))

  -- 2. Extract W_out in E.sᶜ
  obtain ⟨W_out, hw_out_path, hw_out_supp, hw_out_len⟩ :=
    E.reducedGraphPQ_cycle_to_path G hup huq h_ne C hC h_synth
  rw [hk] at hw_out_len


  -- Splicing W_in and W_out gives a cycle in G of length 2^j + 2^k
  -- 1. Extract W_out using cycle_split
  let a : RemainderPQ G E := ⟨u_p, hup⟩
  let b : RemainderPQ G E := ⟨u_q, huq⟩
  have ha : a ∈ C.support := Walk.fst_mem_support_of_mem_edges C h_synth
  have hb : b ∈ C.support := Walk.snd_mem_support_of_mem_edges C h_synth
  have h_ab : a ≠ b := fun h => h_ne (Subtype.ext_iff.mp h)

  let split := cycle_split C hC a b ha hb h_ab

  -- One of w1, w2 is the single edge s(a, b); the other is the path in T of length 2^k - 1
  obtain ⟨W_out, hW_out_path, hW_out_supp, hW_out_len⟩ :
      PathLenIn G (E.sᶜ) u_p u_q (2 ^ k - 1) := by
    -- Using split.length_sum and length_eq_one_of_edge_endpoints
    have h_path := TwoAttachmentGadget.reducedGraphPQ_cycle_to_path G E hup huq h_ne C hC h_synth
    rw [hk] at h_path
    exact h_path

  -- Splicing W_in and W_out gives a cycle in G of length 2^j + 2^k
  have h_splice_len : (2 ^ j - 1) + 1 + (2 ^ k - 1) + 1 = 2 ^ j + 2 ^ k := by
    have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    have hk_pow : 1 ≤ 2 ^ k := Nat.one_le_two_pow
    omega

  have h_not_pow : ¬ IsPowerOfTwo (2 ^ j + 2 ^ k) := by
    intro h_pow
    obtain ⟨W_in, hw_in_path, hw_in_supp, hw_in_len⟩ := h_path_in
    obtain ⟨C', hC'_cycle, hC'_len⟩ :=
      E.exists_crossing_cycle hp hq hw_in_path hw_in_supp hW_out_path hW_out_supp
    have h_len : C'.length = 2 ^ j + 2 ^ k := by
      rw [hC'_len, hw_in_len, hW_out_len]
      have hj1 : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      have hk1 : 1 ≤ 2 ^ k := Nat.one_le_two_pow
      omega
    have h_in : C'.length ∈ CycleLengths G := ⟨E.p, C', hC'_cycle, rfl⟩
    rw [h_len] at h_in
    exact h_min.1.2.1 _ h_in h_pow

  have h_ne_jk : k ≠ j := by
    intro h_eq
    apply h_not_pow
    subst h_eq
    refine ⟨k + 1, ?_⟩
    rw [pow_succ', two_mul]

  exact ⟨k, hk_ge, h_ne_jk, ⟨W_out, hW_out_path, hW_out_supp, hW_out_len⟩, h_not_pow⟩

end Gadget

end DavidNohejl.Erdos.EP64
