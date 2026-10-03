module

public import Mathlib.Data.Sym.Sym2
public import Mathlib.Data.Set.Basic
public import Mathlib.Data.Finset.Card
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open SimpleGraph

open scoped Classical

-- =====================================================================
-- 1. WALK LIFTING ALONG HOMOMORPHISMS / EMBEDDINGS
-- =====================================================================

/-- Lift a walk in a graph `H` on vertex type `S` into `G` on vertex type `V`
    via a mapping `val : S → V` that preserves the edges of `W`.
    We use 'def' because we are constructing Data (a Walk), not proving a Prop. -/
public def walk_lift_to_G {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    G.Walk (val u) (val v) :=
  match W with
  | .nil => .nil
  | .cons (u := u_step) (v := v_step) h_adj W_tail =>
    let d_head : H.Dart := ⟨(u_step, v_step), h_adj⟩
    have hd_mem : d_head ∈ (Walk.cons h_adj W_tail).darts := List.Mem.head _
    have h_G_adj : G.Adj (val u_step) (val v_step) := h_valid d_head hd_mem
    .cons h_G_adj (walk_lift_to_G val W_tail (fun d hd => h_valid d (List.Mem.tail _ hd)))

@[simp]
public lemma walk_lift_to_G_length {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).length = W.length := by
  induction W with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

@[simp]
public lemma walk_lift_to_G_support {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).support = W.support.map val := by
  induction W with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) (ih _)

@[simp]
public lemma walk_lift_to_G_edges {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).edges = W.edges.map (Sym2.map val) := by
  induction W with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) (ih _)

@[simp]
lemma walk_lift_to_G_support_tail {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).support.tail = W.support.tail.map val := by
  cases W with
  | nil => rfl
  | cons _ _ => exact walk_lift_to_G_support val _ _

/-- A lifted walk remains a cycle if `val` is injective on the cycle's support. -/
public lemma walk_lift_to_G_isCycle {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u : S} (W : H.Walk u u)
    (hval_inj : ∀ x ∈ W.support, ∀ y ∈ W.support, val x = val y → x = y)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2))
    (hW_cycle : W.IsCycle) :
    (walk_lift_to_G val W h_valid).IsCycle := by
  constructor
  · -- 1. IsCircuit
    constructor
    · -- a. isTrail
      rw [Walk.isTrail_def, walk_lift_to_G_edges]
      apply List.Nodup.map_on _ hW_cycle.edges_nodup
      intro e1 he1 e2 he2 heq
      induction e1 using Sym2.ind with | _ a b =>
      induction e2 using Sym2.ind with | _ c d =>
      have ha : a ∈ W.support := Walk.fst_mem_support_of_mem_edges W he1
      have hb : b ∈ W.support := Walk.snd_mem_support_of_mem_edges W he1
      have hc : c ∈ W.support := Walk.fst_mem_support_of_mem_edges W he2
      have hd : d ∈ W.support := Walk.snd_mem_support_of_mem_edges W he2
      change s(val a, val b) = s(val c, val d) at heq
      rw [Sym2.eq_iff] at heq
      rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
      · rw [Sym2.eq_iff]; left; exact ⟨hval_inj a ha c hc hac, hval_inj b hb d hd hbd⟩
      · rw [Sym2.eq_iff]; right; exact ⟨hval_inj a ha d hd had, hval_inj b hb c hc hbc⟩

    · -- b. ne_nil
      intro h_nil
      have h_zero : (walk_lift_to_G val W h_valid).length = 0 := by rw [h_nil]; rfl
      rw [walk_lift_to_G_length] at h_zero
      cases W with
      | nil => exact hW_cycle.ne_nil rfl
      | cons _ _ => contradiction

  · -- 2. support_nodup
    rw [walk_lift_to_G_support_tail]
    apply List.Nodup.map_on _ hW_cycle.support_nodup
    intro x hx y hy heq
    have hx_supp : x ∈ W.support := List.mem_of_mem_tail hx
    have hy_supp : y ∈ W.support := List.mem_of_mem_tail hy
    exact hval_inj x hx_supp y hy_supp heq

/-- Helper Lemma: If a walk on the reduced graph never uses the synthetic edge,
    it can be lifted directly to a walk in the original graph G.
    We use 'def' because we are constructing Data (a Walk), not proving a Prop. -/
noncomputable def walk_lift_of_no_synthetic {V : Type*} {G : SimpleGraph V} {p q u v : V}
    (W : (G ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Walk u v)
    (h_no_synth : ∀ d ∈ W.darts, ¬(d.toProd.1 = p ∧ d.toProd.2 = q) ∧ ¬(d.toProd.1 = q ∧ d.toProd.2 = p)) :
    G.Walk u v :=
  walk_lift_to_G id W (by
    intro d hd
    have hadj := d.adj
    rcases hadj with hG | h_synth
    · exact hG
    · exfalso
      have h_edge : s(d.toProd.1, d.toProd.2) ∈ ({s(p, q)} : Set (Sym2 V)) := h_synth.1
      rw [Set.mem_singleton_iff, Sym2.eq_iff] at h_edge
      rcases h_edge with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · exact (h_no_synth d hd).1 ⟨h1, h2⟩
      · exact (h_no_synth d hd).2 ⟨h1, h2⟩)


-- =====================================================================
-- 2. DART SUPPORT LEMMAS
-- =====================================================================

lemma dart_fst_mem_support_native {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) : d.toProd.1 ∈ p.support := by
  induction p with
  | nil => cases hd
  | cons h_adj p_tail ih =>
    -- Using Lean 4's native structured cases on the List.Mem inductive type
    cases hd with
    | head => exact Walk.start_mem_support _
    | tail _ hd_tail => exact List.mem_cons_of_mem _ (ih hd_tail)

public lemma dart_snd_mem_support_native {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) : d.toProd.2 ∈ p.support := by
  induction p with
  | nil => cases hd
  | cons h_adj p_tail ih =>
    cases hd with
    | head => exact List.mem_cons_of_mem _ p_tail.start_mem_support
    | tail _ hd_tail => exact List.mem_cons_of_mem _ (ih hd_tail)


-- =====================================================================
-- 3. CYCLE SPLITTING INTO TWO INTERNALLY DISJOINT PATHS
-- =====================================================================

/-- The physical data extracted from splitting a cycle. -/
public structure CycleSplit {V : Type*} {G : SimpleGraph V} {root : V}
    (cycle : G.Walk root root) (u v : V) where
  w1 : G.Walk u v
  w2 : G.Walk u v
  hp1 : w1.IsPath
  hp2 : w2.IsPath
  hd12 : ∀ x ∈ w1.support, x ∈ w2.support → x = u ∨ x = v
  h_subset : ∀ x, x ∈ w1.support ∨ x ∈ w2.support → x ∈ cycle.support
  length_sum : cycle.length = w1.length + w2.length
  darts_mem : ∀ d ∈ cycle.darts, d.edge ∈ w1.edges ∨ d.edge ∈ w2.edges
  edges_subset : ∀ e, e ∈ w1.edges ∨ e ∈ w2.edges → e ∈ cycle.edges

/-- A cycle can always be split into two internally disjoint paths
    between any two distinct vertices on the cycle. -/
public noncomputable def cycle_split {V : Type*} {G : SimpleGraph V} {root : V}
    (cycle : G.Walk root root) (h_cycle : cycle.IsCycle)
    (u v : V) (hu : u ∈ cycle.support) (hv : v ∈ cycle.support)
    (h_uv : u ≠ v) :
    CycleSplit cycle u v := by
  let rotated := cycle.rotate u hu
  have h_rot_cycle : rotated.IsCycle := h_cycle.rotate hu

  have hv_rot : v ∈ rotated.support := by
    rw [Walk.mem_support_rotate_iff]
    exact hv

  let w1 := rotated.takeUntil v hv_rot
  let w2_raw := rotated.dropUntil v hv_rot
  let w2 := w2_raw.reverse

  have hp1 : w1.IsPath := h_rot_cycle.isPath_takeUntil hv_rot

  have hp2 : w2.IsPath := by
    dsimp [w2, w2_raw]
    have hc := h_rot_cycle.reverse
    rw [← Walk.take_spec rotated hv_rot, Walk.reverse_append] at hc
    exact hc.isPath_of_append_left (Walk.not_nil_of_ne h_uv.symm)

  refine
    { w1 := w1
      w2 := w2
      hp1 := hp1
      hp2 := hp2
      hd12 := ?_
      h_subset := ?_
      length_sum := ?_
      darts_mem := ?_
      edges_subset := ?_ }

  · -- Internally disjoint paths
    intro x hx1 hx2
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · have hx2_raw : x ∈ w2_raw.support := by simpa [w2] using hx2
        have hnodup : (w1.support.tail ++ w2_raw.support.tail).Nodup := by
          have h := h_rot_cycle.support_nodup
          rw [← Walk.take_spec rotated hv_rot] at h
          rw [Walk.support_append] at h
          simpa [w1, w2_raw] using h
        have hdisj := List.disjoint_of_nodup_append hnodup
        have hx1_tail : x ∈ w1.support.tail := by
          have hs : w1.support ≠ [] := w1.support_ne_nil
          obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hs
          rw [has] at hx1 ⊢
          have ha : a = u := by simpa [has] using w1.head_support
          simp [ha, hxu] at hx1
          exact hx1
        have hx2_tail : x ∈ w2_raw.support.tail := by
          have hs : w2_raw.support ≠ [] := w2_raw.support_ne_nil
          obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hs
          rw [has] at hx2_raw ⊢
          have ha : a = v := by simpa [has] using w2_raw.head_support
          simp [ha, hxv] at hx2_raw
          exact hx2_raw
        exact False.elim (hdisj hx1_tail hx2_tail)

  · -- Subset of original cycle
    intro x hx
    rcases hx with hx1 | hx2
    · have hx_rot := Walk.support_takeUntil_subset_support rotated hv_rot hx1
      rw [Walk.mem_support_rotate_iff] at hx_rot
      exact hx_rot
    · have hx_raw : x ∈ w2_raw.support := by simpa [w2] using hx2
      have hx_rot := Walk.support_dropUntil_subset_support rotated hv_rot hx_raw
      rw [Walk.mem_support_rotate_iff] at hx_rot
      exact hx_rot

  · -- length_sum
    have h_take := Walk.take_spec rotated hv_rot
    have h_len_rot : rotated.length = w1.length + w2.length := by
      have h_len_append := congrArg Walk.length h_take.symm
      rw [Walk.length_append] at h_len_append
      dsimp [w1, w2, w2_raw]
      rw [Walk.length_reverse]
      exact h_len_append
    have h_cycle_rot_len : cycle.length = rotated.length := by
      dsimp [rotated, Walk.rotate]
      rw [Walk.length_append, add_comm]
      have h_rot_take := Walk.take_spec cycle hu
      have h_rot_len := congrArg Walk.length h_rot_take
      rw [Walk.length_append] at h_rot_len
      exact h_rot_len.symm
    rw [h_cycle_rot_len, h_len_rot]

  · -- darts_mem
    intro d hd
    have hd_edge : d.edge ∈ cycle.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    have h_cycle_take := Walk.take_spec cycle hu
    have h_cycle_edges : cycle.edges = (cycle.takeUntil u hu).edges ++ (cycle.dropUntil u hu).edges := by
      have h := congrArg Walk.edges h_cycle_take.symm
      rw [Walk.edges_append] at h
      exact h
    have h_rot_edges : rotated.edges = (cycle.dropUntil u hu).edges ++ (cycle.takeUntil u hu).edges := by
      dsimp [rotated, Walk.rotate]
      rw [Walk.edges_append]
    have hd_rot : d.edge ∈ rotated.edges := by
      rw [h_cycle_edges, List.mem_append] at hd_edge
      rw [h_rot_edges, List.mem_append]
      exact hd_edge.symm
    have h_take_rot := Walk.take_spec rotated hv_rot
    have h_rot_split : rotated.edges = w1.edges ++ w2_raw.edges := by
      have h := congrArg Walk.edges h_take_rot.symm
      rw [Walk.edges_append] at h
      exact h
    rw [h_rot_split, List.mem_append] at hd_rot
    rcases hd_rot with h1 | h2
    · exact Or.inl h1
    · right
      dsimp [w2]
      rw [Walk.edges_reverse, List.mem_reverse]
      exact h2

  · -- edges_subset
    rintro e (he1 | he2)
    · have h_take := Walk.take_spec rotated hv_rot
      have he_rot : e ∈ rotated.edges := by
        have h : rotated.edges = w1.edges ++ w2_raw.edges := by
          have ht := congrArg Walk.edges h_take.symm
          rwa [Walk.edges_append] at ht
        rw [h, List.mem_append]
        exact Or.inl he1
      have h_rot_edges : rotated.edges = (cycle.dropUntil u hu).edges ++ (cycle.takeUntil u hu).edges := by
        dsimp [rotated, Walk.rotate]; rw [Walk.edges_append]
      have h_cycle_edges : cycle.edges = (cycle.takeUntil u hu).edges ++ (cycle.dropUntil u hu).edges := by
        have ht := congrArg Walk.edges (Walk.take_spec cycle hu).symm
        rwa [Walk.edges_append] at ht
      rw [h_rot_edges, List.mem_append, or_comm] at he_rot
      rw [h_cycle_edges, List.mem_append]
      exact he_rot
    · have h_take := Walk.take_spec rotated hv_rot
      have he_rot : e ∈ rotated.edges := by
        have h : rotated.edges = w1.edges ++ w2_raw.edges := by
          have ht := congrArg Walk.edges h_take.symm
          rwa [Walk.edges_append] at ht
        rw [h, List.mem_append]
        right
        dsimp [w2] at he2
        rwa [Walk.edges_reverse, List.mem_reverse] at he2
      have h_rot_edges : rotated.edges = (cycle.dropUntil u hu).edges ++ (cycle.takeUntil u hu).edges := by
        dsimp [rotated, Walk.rotate]; rw [Walk.edges_append]
      have h_cycle_edges : cycle.edges = (cycle.takeUntil u hu).edges ++ (cycle.dropUntil u hu).edges := by
        have ht := congrArg Walk.edges (Walk.take_spec cycle hu).symm
        rwa [Walk.edges_append] at ht
      rw [h_rot_edges, List.mem_append, or_comm] at he_rot
      rw [h_cycle_edges, List.mem_append]
      exact he_rot

-- =====================================================================
-- 4. PATH LENGTH REDUCTION VIA ENDPOINT EDGE
-- =====================================================================

/-- If a path from `u` to `v` uses the edge `{u, v}` directly, it must be *only*
    that edge — nodup support rules out the edge appearing anywhere but as the
    sole step, and rules out anything coming after it. -/
public lemma _root_.SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints
    {V : Type*} {G : SimpleGraph V}
    {u v : V} {p : G.Walk u v} (hp : p.IsPath) (he : s(u, v) ∈ p.edges) :
    p.length = 1 := by
  cases p with
  | nil => simp [Walk.edges_nil] at he
  | cons h_adj p_tail =>
    rw [Walk.edges_cons, List.mem_cons] at he
    rcases he with h_first | h_rest
    · -- The very first edge is `s(u,v)` itself: forces the middle vertex to be `v`.
      rcases Sym2.eq_iff.mp h_first with ⟨-, rfl⟩ | ⟨hu, -⟩
      · -- `p_tail : G'.Walk v v` must be nil, else `v` repeats in the support.
        have h_support_eq := Walk.support_cons h_adj p_tail
        have h_nodup := hp.support_nodup
        rw [h_support_eq, List.nodup_cons] at h_nodup
        have h_tail_nil : p_tail = Walk.nil := by
          cases p_tail with
          | nil => rfl
          | cons h_adj' p_tail' =>
            exfalso
            have hv_mem := Walk.end_mem_support p_tail'
            have h_support_eq' := Walk.support_cons h_adj' p_tail'
            rw [h_support_eq', List.nodup_cons] at h_nodup
            exact h_nodup.2.1 hv_mem
        rw [h_tail_nil]; rfl
      · exact absurd hu h_adj.ne
    · -- The edge occurs later: then `u` reappears in `p_tail.support`, contradicting nodup.
      exfalso
      obtain ⟨d, hd_mem, hd_edge⟩ := List.mem_map.mp h_rest
      have hd_pair : s(d.toProd.1, d.toProd.2) = s(u, v) := by rw [← hd_edge]; rfl
      have hu_or : d.toProd.1 = u ∨ d.toProd.2 = u := by
        rcases Sym2.eq_iff.mp hd_pair with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hu_mem : u ∈ p_tail.support := by
        rcases hu_or with h1 | h2
        · exact h1 ▸ dart_fst_mem_support_native p_tail d hd_mem
        · exact h2 ▸ dart_snd_mem_support_native p_tail d hd_mem
      have h_support_eq := Walk.support_cons h_adj p_tail
      have h_nodup := hp.support_nodup
      rw [h_support_eq, List.nodup_cons] at h_nodup
      exact h_nodup.1 hu_mem

end DavidNohejl.Erdos.EP64
