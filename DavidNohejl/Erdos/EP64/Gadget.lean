import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic
import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

/-
TODO move all lemmas regarding TwoAttachmentGadget from Basic here
 -/


universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

open scoped Classical



section GraphBoundedness

-- 1. Add [Fintype V] so IsTwoAttachmentGadget can be synthesized
variable {V : Type*} [Fintype V]
variable (G : SimpleGraph V)

/-- A two-attachment gadget: a vertex set `s` containing two distinct ports
    `p, q`, such that within the *induced* subgraph `G.induce s`, `p`
    and `q` have internal degree 2, every other vertex of `s` has internal
    degree 3, and no vertex of `s` other than `p, q` has any `G`-neighbor outside `s`. -/
structure TwoAttachmentGadget where
  s : Set V
  p : V
  q : V
  hp_mem : p ∈ s
  hq_mem : q ∈ s
  h_ne : p ≠ q
  h_proper : s ≠ Set.univ
  h_deg_p : (G.induce s).degree (⟨p, hp_mem⟩ : s) = 2
  h_deg_q : (G.induce s).degree (⟨q, hq_mem⟩ : s) = 2
  h_deg_rest : ∀ v : s, (v : V) ≠ p → (v : V) ≠ q → (G.induce s).degree v = 3
  h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ s
  h_size : 2 * Fintype.card s ≤ Fintype.card V + 2


/-- The gadget shape as a subgraph: exactly two attachments of internal degree 2,
    everything else inside the subgraph has internal degree 3. -/
structure IsTwoAttachmentGadget
    {V : Type*} [Fintype V] (G : SimpleGraph V) (H : G.Subgraph) (p q : V) : Prop where
  hp_in      : p ∈ H.verts
  hq_in      : q ∈ H.verts
  h_ne       : p ≠ q
  h_deg_p    : H.degree p = 2
  h_deg_q    : H.degree q = 2
  h_deg_rest : ∀ v ∈ H.verts, v ≠ p → v ≠ q → H.degree v = 3



/-- A physical sequence of two-attachment gadgets embedded along a cycle. -/
structure EmbeddedGadgetChain (G : SimpleGraph V) (p q : V) where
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

  -- The physical sequence of subgraphs representing the gadgets
  gadgets : ℕ → G.Subgraph

  -- Every adjacent pair in the cut_vertices list forms an IsTwoAttachmentGadget
  h_gadgets : ∀ (i : ℕ) (hi : i < N),
    IsTwoAttachmentGadget G (gadgets i)
      (cut_vertices.get ⟨i, by rw [h_len]; omega⟩)
      (cut_vertices.get ⟨i + 1, by rw [h_len]; omega⟩)

  IsMaximal : Prop

end GraphBoundedness


-- =====================================================================
-- TWO-ATTACHMENT GADGET (Set-based: induced is automatic, sealed is explicit)
-- =====================================================================

section Gadget

variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V)



/-- Swap the roles of ports `p` and `q`. -/
def TwoAttachmentGadget.symm {G : SimpleGraph V}(E : TwoAttachmentGadget G) : TwoAttachmentGadget G where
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

@[simp]
lemma TwoAttachmentGadget.symm_symm {G : SimpleGraph V}(E : TwoAttachmentGadget G) : E.symm.symm = E := by
  cases E
  rfl

/-- The number of `G`-edges leaving the gadget at port `p`. -/
noncomputable def TwoAttachmentGadget.extP (E : TwoAttachmentGadget G) : ℕ :=
  G.degree E.p - 2

/-- The number of `G`-edges leaving the gadget at port `q`. -/
noncomputable def TwoAttachmentGadget.extQ (E : TwoAttachmentGadget G) : ℕ :=
  G.degree E.q - 2

/-- In a minimal counterexample `G` — which by `IsMinimalCounterexample` is
    exactly 3-regular (`DegreeThree`), not merely min-degree ≥ 3 — port `p`
    has *exactly* one external neighbor: `h_min.1 E.p` gives `G.degree E.p = 3`
    outright, and `E.extP G := G.degree E.p - 2` collapses to `1` by
    arithmetic alone. This sharpens `one_le_extP` (only `≥ 1`) to an equality,
    and its counterpart below collapses the four `(extP, extQ)` regimes
    considered later (`ge2_ge2`, `ext1_ge2`, `ge2_ext1`, `ext1_ext1`) to the
    single regime `(1, 1)` for every gadget that actually arises here: the
    other three regimes are vacuous. -/
lemma TwoAttachmentGadget.extP_eq_one
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G) :
    E.extP G = 1 := by
  have h3 : G.degree E.p = 3 := h_min.2 E.p
  unfold TwoAttachmentGadget.extP
  omega

/-- By the same argument applied to `q`: port `q` has exactly one external
    neighbor in a minimal counterexample. -/
lemma TwoAttachmentGadget.extQ_eq_one
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G) :
    E.extQ G = 1 := by
  have h3 : G.degree E.q = 3 := h_min.2 E.q
  unfold TwoAttachmentGadget.extQ
  omega

@[simp]
lemma TwoAttachmentGadget.extQ_eq_symm_extP {G : SimpleGraph V}(E : TwoAttachmentGadget G) :
    E.extQ G = E.symm.extP G := by
  unfold TwoAttachmentGadget.extQ TwoAttachmentGadget.extP TwoAttachmentGadget.symm
  rfl


@[simps]
def TwoAttachmentGadget.toSubgraph {G : SimpleGraph V} (E : TwoAttachmentGadget G) : G.Subgraph where
  verts := E.s
  Adj u v := G.Adj u v ∧ u ∈ E.s ∧ v ∈ E.s
  adj_sub := fun h => h.1
  edge_vert := fun h => h.2.1
  symm := by
    constructor
    intro u v h
    exact ⟨h.1.symm, h.2.2, h.2.1⟩

/-- Any two `Fintype` instances on the same type yield the exact same cardinality.
    This bypasses Lean 4's typeclass cache diamond entirely. -/
lemma fintype_card_eq {α : Type*} (i1 i2 : Fintype α) :
    @Fintype.card α i1 = @Fintype.card α i2 := by
  have h : i1.elems = i2.elems := by
    ext x
    exact iff_of_true (i1.complete x) (i2.complete x)
  exact congrArg Finset.card h

lemma extP_card
    (E : TwoAttachmentGadget G)
    [Fintype {w : G.neighborSet E.p // w.val ∉ E.s}] :
    Fintype.card {w : G.neighborSet E.p // w.val ∉ E.s} = E.extP G := by
  classical
  rw [TwoAttachmentGadget.extP]
  rw [← SimpleGraph.card_neighborSet_eq_degree]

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
    have h_val_eq : (e_fun a).val = (e_fun b).val := congrArg Subtype.val h_eq
    cases a <;> cases b
    · rename_i w1 w2
      apply congrArg Sum.inl
      apply Subtype.ext; apply Subtype.ext
      exact h_val_eq
    · rename_i w_in w_out
      exfalso
      have h1 := w_in.val.property
      rw [h_val_eq] at h1
      exact w_out.property h1
    · rename_i w_out w_in
      exfalso
      have h1 := w_in.val.property
      rw [← h_val_eq] at h1
      exact w_out.property h1
    · rename_i w1 w2
      apply congrArg Sum.inr
      apply Subtype.ext
      exact Subtype.ext h_val_eq

  have h_equiv := Equiv.ofBijective e_fun ⟨h_inj, h_surj⟩
  have h_card_eq := Fintype.card_congr h_equiv
  rw [Fintype.card_sum] at h_card_eq

  have h_in_card : Fintype.card InNeighbors = 2 := by
    unfold InNeighbors
    have h_deg := E.h_deg_p
    rw [← SimpleGraph.card_neighborSet_eq_degree] at h_deg
    exact (fintype_card_eq _ _).trans h_deg

  rw [h_in_card] at h_card_eq

  have h_same_rhs : Fintype.card (G.neighborSet E.p) = Fintype.card ↑(G.neighborSet E.p) :=
    fintype_card_eq _ _
  rw [h_same_rhs] at h_card_eq

  -- Directly rewrite using h_card_eq : 2 + card(Ext) = card(neighborSet)
  rw [← h_card_eq]
  -- After `rw [← h_card_eq]`, the goal is:
  -- card(...) = (2 + card(...)) - 2
  exact (Nat.add_sub_cancel_left 2 _).symm

/-- The remainder vertex type when port `p` is suppressed alongside the interior:
    every vertex except `s \ {q}` is retained (so `q` survives, but `p` is removed). -/
def TwoAttachmentGadget.RemainderP (E : TwoAttachmentGadget G) : Set V :=
  (E.s \ {E.q})ᶜ

/-- When `extP = 1`, port `p` has a unique neighbor outside the gadget `s`. -/
lemma TwoAttachmentGadget.exists_unique_ext_neighbor_p
    (E : TwoAttachmentGadget G)
    (h_extP : E.extP G = 1) :
    ∃ (u_p : V), G.Adj E.p u_p ∧ u_p ∉ E.s ∧
      ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p := by
  classical

  -- Apply extP_card to show the subtype of external neighbors has cardinality 1
  have h_card : Fintype.card {w : G.neighborSet E.p // w.val ∉ E.s} = 1 := by
    rw [extP_card G E, h_extP]

    -- A finite type of cardinality 1 has a unique element
  obtain ⟨⟨⟨u_p, hu_adj⟩, hu_notin⟩, hu_uniq⟩ := Fintype.card_eq_one_iff.mp h_card

  -- hu_adj : u ∈ G.neighborSet E.p (which is G.Adj E.p u)
  -- hu_notin : u ∉ E.s
  refine ⟨u_p, hu_adj, hu_notin, ?_⟩
  intro w hw_adj hw_notin
  have hw_mem : (⟨⟨w, hw_adj⟩, hw_notin⟩ : {w : G.neighborSet E.p // w.val ∉ E.s}) =
      ⟨⟨u_p, hu_adj⟩, hu_notin⟩ := hu_uniq ⟨⟨w, hw_adj⟩, hw_notin⟩
  exact congrArg (Subtype.val ∘ Subtype.val) hw_mem

/-- When `extQ G = 1`, port `q` has exactly one neighbor outside gadget set `s`. -/
lemma TwoAttachmentGadget.exists_unique_ext_neighbor_q
    (E : TwoAttachmentGadget G)
    (h_extQ : E.extQ G = 1) :
    ∃ u_q, G.Adj E.q u_q ∧ u_q ∉ E.s ∧ ∀ (w : V), G.Adj E.q w → w ∉ E.s → w = u_q := by
  exact TwoAttachmentGadget.exists_unique_ext_neighbor_p G E.symm h_extQ

/-- The remainder vertex type when BOTH ports are deleted alongside the interior:
    all vertices outside gadget `s`. -/
def TwoAttachmentGadget.RemainderPQ (E : TwoAttachmentGadget G) : Set V :=
  E.sᶜ

/-- The double-suppression reduced graph G'_{PQ}: deletes entire set `s`
    and places a synthetic edge between `u_p` and `u_q`. -/
def TwoAttachmentGadget.reducedGraphPQ {G : SimpleGraph V} (E : TwoAttachmentGadget G)
    (u_p u_q : V) (_hu_p : u_p ∉ E.s) (_hu_q : u_q ∉ E.s) (h_ne : u_p ≠ u_q) :
    SimpleGraph E.RemainderPQ where
  Adj u v :=
    G.Adj u.1 v.1 ∨
    (u.1 = u_p ∧ v.1 = u_q) ∨
    (u.1 = u_q ∧ v.1 = u_p)
  symm := ⟨by
    intro u v h
    rcases h with h | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact Or.inl h.symm
    · exact Or.inr (Or.inr ⟨h2, h1⟩)
    · exact Or.inr (Or.inl ⟨h2, h1⟩)⟩
  loopless := ⟨by
    intro u h
    rcases h with h_adj | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact G.loopless.irrefl u.1 h_adj
    · exact h_ne (h1.symm.trans h2)
    · exact h_ne (h2.symm.trans h1)⟩

/-- Prepending an edge `(u, v)` to a path `p` from `v` to `w` yields a valid path,
    provided `u` does not appear anywhere in `p.support`. -/
lemma TwoAttachmentGadget.walk_cons_isPath_of_not_mem
    {u v w : V} (h_adj : G.Adj u v)
    (p : G.Walk v w) (hp : p.IsPath) (hu : u ∉ p.support) :
    (_root_.SimpleGraph.Walk.cons h_adj p).IsPath := by
  refine ⟨⟨?_⟩, ?_⟩
  · rw [_root_.SimpleGraph.Walk.edges_cons, List.nodup_cons]
    refine ⟨?_, hp.edges_nodup⟩
    intro h_mem
    have hu_in : u ∈ p.support :=
      _root_.SimpleGraph.Walk.mem_support_of_mem_edges h_mem (Sym2.mem_mk_left u v)
    exact hu hu_in
  · rw [_root_.SimpleGraph.Walk.support_cons, List.nodup_cons]
    exact ⟨hu, hp.support_nodup⟩

open Classical in
noncomputable instance (E : TwoAttachmentGadget G) : Fintype E.RemainderP :=
  Subtype.fintype _

open Classical in
noncomputable instance (E : TwoAttachmentGadget G) : DecidableEq E.RemainderP :=
  inferInstanceAs (DecidableEq {v : V // v ∈ (E.s \ {E.q})ᶜ})


/-- Any edge between a vertex outside `s` and a vertex inside `s` must land on `p` or `q`. -/
lemma TwoAttachmentGadget.mem_pq_of_adj_not_mem_s
    (E : TwoAttachmentGadget G) {u v : V}
    (hu : u ∉ E.s) (hv : v ∈ E.s) (hadj : G.Adj u v) :
    v = E.p ∨ v = E.q := by
  by_contra h_not_pq
  push Not at h_not_pq
  have hu_in_s : u ∈ E.s :=
    E.h_sealed v hv h_not_pq.1 h_not_pq.2 u hadj.symm
  exact hu hu_in_s

/-- In G'_{PQ}, the degree of u_p is identical to its degree in G. -/
lemma TwoAttachmentGadget.reducedGraphPQ_degree_up
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_adj : G.Adj E.p u_p) (hu_p_notin : u_p ∉ E.s)
    (_hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q)
    [∀ v, Fintype ((E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).neighborSet v)] :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).degree ⟨u_p, hu_p_notin⟩ = G.degree u_p := by
  classical
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
  let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩
  have h_synth_adj : G'.Adj node_up node_uq := Or.inr (Or.inl ⟨rfl, rfl⟩)

  have e_split :
      {x : G'.neighborSet node_up // x.1 = node_uq} ⊕
      {x : G'.neighborSet node_up // x.1 ≠ node_uq} ≃
      G'.neighborSet node_up :=
    Equiv.sumCompl (fun x : G'.neighborSet node_up => x.1 = node_uq)

  have h_left : Fintype.card {x : G'.neighborSet node_up // x.1 = node_uq} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨node_uq, h_synth_adj⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x, hx⟩, hxu⟩
    exact Subtype.ext (Subtype.ext hxu)

  have e_right :
      {x : G'.neighborSet node_up // x.1 ≠ node_uq} ≃
      {w : G.neighborSet u_p // w.val ≠ E.p} := by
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
        have hw_notin : w ∉ E.s := by
          intro hw_s
          have := E.mem_pq_of_adj_not_mem_s G hu_p_notin hw_s hadj
          rcases this with rfl | rfl
          · exact hne_p rfl
          · have : u_p = u_q := hu_q_uniq u_p hadj.symm hu_p_notin
            exact h_ne this
        have hne_uq : (⟨w, hw_notin⟩ : E.RemainderPQ) ≠ node_uq := by
          intro h_eq
          have : w = u_q := congrArg Subtype.val h_eq
          exact h_no_chord (this ▸ hadj)
        ⟨⟨⟨w, hw_notin⟩, Or.inl hadj⟩, hne_uq⟩
    refine ⟨to_fun, inv_fun, ?_, ?_⟩
    · rintro ⟨⟨w, hw_adj⟩, hne⟩
      apply Subtype.ext; apply Subtype.ext; rfl
    · rintro ⟨⟨w, hadj⟩, hne_p⟩
      apply Subtype.ext; apply Subtype.ext; rfl

  rw [← SimpleGraph.card_neighborSet_eq_degree]
  have h_split_card :
      Fintype.card (G'.neighborSet node_up) =
        Fintype.card {x : G'.neighborSet node_up // x.1 = node_uq} +
        Fintype.card {x : G'.neighborSet node_up // x.1 ≠ node_uq} := by
    rw [← Fintype.card_sum]
    exact (Fintype.card_congr e_split).symm

  have e_split_G :
      {w : G.neighborSet u_p // w.1 = E.p} ⊕
      {w : G.neighborSet u_p // w.1 ≠ E.p} ≃
      G.neighborSet u_p :=
    Equiv.sumCompl (fun w : G.neighborSet u_p => w.1 = E.p)

  have h1 : Fintype.card {w : G.neighborSet u_p // w.1 = E.p} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨E.p, hu_p_adj.symm⟩, rfl⟩, ?_⟩
    rintro ⟨⟨w, hw⟩, hw_eq⟩
    exact Subtype.ext (Subtype.ext hw_eq)

  calc Fintype.card (G'.neighborSet node_up)
      = Fintype.card {x : G'.neighborSet node_up // x.1 = node_uq} +
        Fintype.card {x : G'.neighborSet node_up // x.1 ≠ node_uq} := h_split_card
    _ = 1 + Fintype.card {w : G.neighborSet u_p // w.1 ≠ E.p} := by
        rw [h_left, Fintype.card_congr e_right]
    _ = Fintype.card {w : G.neighborSet u_p // w.1 = E.p} +
        Fintype.card {w : G.neighborSet u_p // w.1 ≠ E.p} := by
        rw [h1]
    _ = Fintype.card (G.neighborSet u_p) := by
        rw [← Fintype.card_sum]
        exact Fintype.card_congr e_split_G
    _ = G.degree u_p := SimpleGraph.card_neighborSet_eq_degree G u_p

/-- In G'_{PQ}, the degree of u_q is identical to its degree in G. -/
lemma TwoAttachmentGadget.reducedGraphPQ_degree_uq
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_adj : G.Adj E.q u_q) (hu_q_notin : u_q ∉ E.s)
    (_hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q)
    [∀ v, Fintype ((E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).neighborSet v)] :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).degree ⟨u_q, hu_q_notin⟩ = G.degree u_q := by
  classical
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
  let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩
  have h_synth_adj : G'.Adj node_uq node_up := Or.inr (Or.inr ⟨rfl, rfl⟩)

  have e_split :
      {x : G'.neighborSet node_uq // x.1 = node_up} ⊕
      {x : G'.neighborSet node_uq // x.1 ≠ node_up} ≃
      G'.neighborSet node_uq :=
    Equiv.sumCompl (fun x : G'.neighborSet node_uq => x.1 = node_up)

  have h_left : Fintype.card {x : G'.neighborSet node_uq // x.1 = node_up} = 1 := by
    apply Fintype.card_eq_one_iff.mpr
    refine ⟨⟨⟨node_up, h_synth_adj⟩, rfl⟩, ?_⟩
    rintro ⟨⟨x, hx⟩, hxu⟩
    exact Subtype.ext (Subtype.ext hxu)

  have e_right :
      {x : G'.neighborSet node_uq // x.1 ≠ node_up} ≃
      {w : G.neighborSet u_q // w.val ≠ E.q} := by
    let to_fun : {x : G'.neighborSet node_uq // x.1 ≠ node_up} → {w : G.neighborSet u_q // w.val ≠ E.q} :=
      fun x =>
        let w_nbr := x.1
        let hne := x.2
        let w : E.RemainderPQ := w_nbr.1
        have hadj : G.Adj u_q w.val := by
          have hw_adj := w_nbr.2
          dsimp [G', TwoAttachmentGadget.reducedGraphPQ] at hw_adj
          rcases hw_adj with h_orig | ⟨h1, -⟩ | ⟨-, h2⟩
          · exact h_orig
          · exact absurd h1 h_ne.symm
          · exact absurd (Subtype.ext h2) hne
        have hne_q : w.val ≠ E.q := fun hq => w.property (hq ▸ E.hq_mem)
        ⟨⟨w.val, hadj⟩, hne_q⟩

    let inv_fun : {w : G.neighborSet u_q // w.val ≠ E.q} → {x : G'.neighborSet node_uq // x.1 ≠ node_up} :=
      fun ⟨⟨w, hadj⟩, hne_q⟩ =>
        have hw_notin : w ∉ E.s := by
          intro hw_s
          have := E.mem_pq_of_adj_not_mem_s G hu_q_notin hw_s hadj
          rcases this with rfl | rfl
          · have : u_q = u_p := hu_p_uniq u_q hadj.symm hu_q_notin
            exact h_ne.symm this
          · exact hne_q rfl
        have hne_up : (⟨w, hw_notin⟩ : E.RemainderPQ) ≠ node_up := by
          intro h_eq
          have : w = u_p := congrArg Subtype.val h_eq
          exact h_no_chord (this ▸ hadj.symm)
        ⟨⟨⟨w, hw_notin⟩, Or.inl hadj⟩, hne_up⟩

    refine ⟨to_fun, inv_fun, ?_, ?_⟩
    · rintro ⟨⟨w, hw_adj⟩, hne⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl
    · rintro ⟨⟨w, hadj⟩, hne_q⟩
      apply Subtype.ext
      apply Subtype.ext
      rfl

  rw [← SimpleGraph.card_neighborSet_eq_degree]
  calc Fintype.card (G'.neighborSet node_uq)
      = Fintype.card {x : G'.neighborSet node_uq // x.1 = node_up} +
        Fintype.card {x : G'.neighborSet node_uq // x.1 ≠ node_up} := by
        rw [← Fintype.card_sum, Fintype.card_congr e_split]
    _ = 1 + Fintype.card {w : G.neighborSet u_q // w.val ≠ E.q} := by
        rw [h_left, Fintype.card_congr e_right]
    _ = Fintype.card (G.neighborSet u_q) := by
        have e_split_G :
            {w : G.neighborSet u_q // w.val = E.q} ⊕
            {w : G.neighborSet u_q // w.val ≠ E.q} ≃
            G.neighborSet u_q := Equiv.sumCompl (fun w : G.neighborSet u_q => w.val = E.q)
        have h1 : Fintype.card {w : G.neighborSet u_q // w.1 = E.q} = 1 := by
          apply Fintype.card_eq_one_iff.mpr
          refine ⟨⟨⟨E.q, hu_q_adj.symm⟩, rfl⟩, ?_⟩
          rintro ⟨⟨w, hw⟩, hw_eq⟩
          exact Subtype.ext (Subtype.ext hw_eq)
        rw [← Fintype.card_congr e_split_G, Fintype.card_sum, h1]
    _ = G.degree u_q := SimpleGraph.card_neighborSet_eq_degree G u_q

/-- In G'_{PQ}, any vertex distinct from u_p and u_q preserves its exact degree in G. -/
lemma TwoAttachmentGadget.reducedGraphPQ_degree_mid
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q)
    (v : E.RemainderPQ) (h1 : (v : V) ≠ u_p) (h2 : (v : V) ≠ u_q)
    [∀ x, Fintype ((E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).neighborSet x)] :
    (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).degree v = G.degree (v : V) := by
  classical
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  have e_iso : G'.neighborSet v ≃ G.neighborSet (v : V) := by
    let to_fun : G'.neighborSet v → G.neighborSet (v : V) :=
      fun ⟨w, hw_adj⟩ =>
        have hadj : G.Adj (v : V) (w : V) := by
          rcases hw_adj with hadj | ⟨hv, -⟩ | ⟨hv, -⟩
          · exact hadj
          · exact absurd hv h1
          · exact absurd hv h2
        ⟨(w : V), hadj⟩
    let inv_fun : G.neighborSet (v : V) → G'.neighborSet v :=
      fun ⟨w, hadj⟩ =>
        have hw_not_s : w ∉ E.s := by
          intro hw_s
          have := TwoAttachmentGadget.mem_pq_of_adj_not_mem_s G E v.property hw_s hadj
          rcases this with rfl | rfl
          · exact h1 (hu_p_uniq (v : V) hadj.symm v.property)
          · exact h2 (hu_q_uniq (v : V) hadj.symm v.property)
        ⟨⟨w, hw_not_s⟩, Or.inl hadj⟩
    refine ⟨to_fun, inv_fun, ?_, ?_⟩
    · rintro ⟨w, hw⟩; apply Subtype.ext; apply Subtype.ext; rfl
    · rintro ⟨w, hw⟩; apply Subtype.ext; rfl

  rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
  exact Fintype.card_congr e_iso


/-- Minimum degree of the double-suppressed graph is at least 3. -/
lemma TwoAttachmentGadget.reducedGraphPQ_min_deg
    (E : TwoAttachmentGadget G) (h_min : IsMinimalCounterExample G)
    {u_p u_q : V}
    (hu_p_adj : G.Adj E.p u_p) (hu_p_notin : u_p ∉ E.s)
    (hu_p_uniq : ∀ w, G.Adj E.p w → w ∉ E.s → w = u_p)
    (hu_q_adj : G.Adj E.q u_q) (hu_q_notin : u_q ∉ E.s)
    (hu_q_uniq : ∀ w, G.Adj E.q w → w ∉ E.s → w = u_q)
    (h_ne : u_p ≠ u_q) (h_no_chord : ¬ G.Adj u_p u_q) :
    ∀ v : E.RemainderPQ, 3 ≤ (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).degree v := by
  classical
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  intro v
  by_cases h1 : (v : V) = u_p
  · have hv_eq : v = ⟨u_p, hu_p_notin⟩ := Subtype.ext h1
    rw [hv_eq]
    rw [E.reducedGraphPQ_degree_up G u_p u_q hu_p_adj hu_p_notin hu_p_uniq hu_q_notin hu_q_uniq h_ne h_no_chord]
    exact h_min.1 u_p
  by_cases h2 : (v : V) = u_q
  · have hv_eq : v = ⟨u_q, hu_q_notin⟩ := Subtype.ext h2
    rw [hv_eq]
    rw [E.reducedGraphPQ_degree_uq G u_p u_q hu_p_notin hu_p_uniq hu_q_adj hu_q_notin hu_q_uniq h_ne h_no_chord]
    exact h_min.1 u_q
  · have h_mid_deg : G'.degree v = G.degree (v : V) :=
      E.reducedGraphPQ_degree_mid G u_p u_q hu_p_notin hu_p_uniq hu_q_notin hu_q_uniq h_ne v h1 h2
    rw [h_mid_deg]
    exact h_min.1 (v : V)

theorem TwoAttachmentGadget.remainderPQ_card_lt (E : TwoAttachmentGadget G) :
    Fintype.card E.RemainderPQ < Fintype.card V := by
  classical
  have hp_not : E.p ∉ E.RemainderPQ := fun hp => hp E.hp_mem
  exact Fintype.card_subtype_lt hp_not

/-- Sandwiching a path between `u_p` and `u_q` avoiding `s` with the edges `(p, u_p)`
    and `(u_q, q)` yields an external path between `p` and `q` of length `w.length + 2`. -/
lemma TwoAttachmentGadget.path_sandwich_ends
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

  have hw_p_path : (SimpleGraph.Walk.cons hu_p_adj w).IsPath :=
    TwoAttachmentGadget.walk_cons_isPath_of_not_mem G hu_p_adj w hw_path hp_notin_w

  let w_full : G.Walk E.p E.q := (SimpleGraph.Walk.cons hu_p_adj w).concat hu_q_adj.symm

  have hq_notin_cons : E.q ∉ (SimpleGraph.Walk.cons hu_p_adj w).support := by
    rw [SimpleGraph.Walk.support_cons, List.mem_cons]
    rintro (heq | hq_w)
    · exact E.h_ne.symm heq
    · exact hq_notin_w hq_w

  have hw_full_path : w_full.IsPath := by
    refine ⟨⟨?_⟩, ?_⟩
    · rw [SimpleGraph.Walk.edges_concat, List.nodup_concat]
      refine ⟨?_, hw_p_path.edges_nodup⟩
      intro h_mem
      have hq_in : E.q ∈ (SimpleGraph.Walk.cons hu_p_adj w).support :=
        SimpleGraph.Walk.mem_support_of_mem_edges h_mem (Sym2.mem_mk_right u_q E.q)
      exact hq_notin_cons hq_in
    · rw [SimpleGraph.Walk.support_concat]
      rw [List.nodup_append]
      refine ⟨hw_p_path.support_nodup, List.nodup_singleton _, ?_⟩
      intro x hx y hy hxy
      rw [List.mem_singleton] at hy
      subst hy hxy
      exact hq_notin_cons hx

  refine ⟨w_full, hw_full_path, ?_, ?_, ?_⟩
  · intro x hx h_diff
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at hx
    rcases hx with hx_cons | hx_q
    · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hx_cons
      rcases hx_cons with rfl | hx_w
      · exact h_diff.2 (Or.inl rfl)
      · exact hw_supp x hx_w h_diff.1
    · rw [List.mem_singleton] at hx_q
      subst hx_q
      exact h_diff.2 (Or.inr rfl)
  · show w_full.length = w.length + 2
    change ((SimpleGraph.Walk.cons hu_p_adj w).concat hu_q_adj.symm).length = w.length + 2
    rw [SimpleGraph.Walk.length_concat, SimpleGraph.Walk.length_cons]
  · -- NEW: chordlessness of w_full, given chordlessness of w
    intro a ha b hb ha_pq hb_pq hab hadj
    rw [SimpleGraph.Walk.support_concat, List.mem_append] at ha hb
    have ha_w : a ∈ w.support := by
      rcases ha with ha_cons | ha_q
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at ha_cons
        rcases ha_cons with rfl | ha_w
        · exact absurd (Or.inl rfl) ha_pq
        · exact ha_w
      · rw [List.mem_singleton] at ha_q
        exact absurd (Or.inr ha_q) ha_pq
    have hb_w : b ∈ w.support := by
      rcases hb with hb_cons | hb_q
      · rw [SimpleGraph.Walk.support_cons, List.mem_cons] at hb_cons
        rcases hb_cons with rfl | hb_w
        · exact absurd (Or.inl rfl) hb_pq
        · exact hb_w
      · rw [List.mem_singleton] at hb_q
        exact absurd (Or.inr hb_q) hb_pq
    have h_e_in_w : s(a, b) ∈ w.edges := hw_chordless a ha_w b hb_w hab hadj
    show s(a, b) ∈ w_full.edges
    rw [SimpleGraph.Walk.edges_concat, List.concat_eq_append, List.mem_append]
    left
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons]
    right
    exact h_e_in_w


end Gadget

end DavidNohejl.Erdos.EP64
