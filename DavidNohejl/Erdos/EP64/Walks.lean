import Lean.Linter
import Mathlib.Data.Sym.Sym2
import Mathlib.Data.Nat.Log
import Mathlib.Data.Set.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Data.Nat.Basic
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

-- Helper Lemma: If a walk on the reduced graph never uses the synthetic edge,
-- it can be lifted directly to a walk in the original graph G.
-- We use 'def' because we are constructing Data (a Walk), not proving a Prop.
noncomputable def walk_lift_of_no_synthetic {V : Type*} {G : SimpleGraph V} {p q u v : V}
    (W : (G ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Walk u v)
    (h_no_synth : ∀ d ∈ W.darts, ¬(d.toProd.1 = p ∧ d.toProd.2 = q) ∧ ¬(d.toProd.1 = q ∧ d.toProd.2 = p)) :
    G.Walk u v :=
  match W with
  | SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | SimpleGraph.Walk.cons (u := u_step) (v := v_step) (w := w_step) h_adj W_tail =>
    have _ : Decidable (G.Adj u_step v_step) := Classical.propDecidable _
    if h_G : G.Adj u_step v_step then
      SimpleGraph.Walk.cons h_G (walk_lift_of_no_synthetic W_tail (fun d hd => h_no_synth d (List.Mem.tail _ hd)))
    else
      False.elim (by
        have h_synth : (SimpleGraph.fromEdgeSet {s(p, q)}).Adj u_step v_step := by
          rcases h_adj with h1 | h2
          · exact False.elim (h_G h1)
          · exact h2

        let d_head : (G ⊔ SimpleGraph.fromEdgeSet {s(p, q)}).Dart := ⟨(u_step, v_step), h_adj⟩
        -- Removed the `_ _` that caused the 'Function expected' error.
        -- Walk.darts evaluates to a list where `d_head` is the first element.
        have hd_mem : d_head ∈ (SimpleGraph.Walk.cons h_adj W_tail).darts := List.Mem.head _
        have h_head := h_no_synth d_head hd_mem

        simp [SimpleGraph.fromEdgeSet] at h_synth
        rcases h_synth with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · exact h_head.1 ⟨rfl, rfl⟩
        · exact h_head.2 ⟨rfl, rfl⟩
      )

noncomputable def walk_lift_to_G {V : Type*} {G : SimpleGraph V}
    {S : Type*} (val : S → V) {H : SimpleGraph S} {u v : S}
    (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    G.Walk (val u) (val v) :=
  match W with
  | SimpleGraph.Walk.nil => SimpleGraph.Walk.nil
  | SimpleGraph.Walk.cons (u := u_step) (v := v_step) (w := w_step) h_adj W_tail =>
    let d_head : H.Dart := ⟨(u_step, v_step), h_adj⟩
    have hd_mem : d_head ∈ (SimpleGraph.Walk.cons h_adj W_tail).darts := List.Mem.head _
    have h_G_adj : G.Adj (val u_step) (val v_step) := h_valid d_head hd_mem
    SimpleGraph.Walk.cons h_G_adj (walk_lift_to_G val W_tail (fun d hd => h_valid d (List.Mem.tail _ hd)))

@[simp]
lemma walk_lift_to_G_length {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).length = W.length := by
  induction W with
  | nil => rfl
  | cons _ _ ih => exact congrArg Nat.succ (ih _)

@[simp]
lemma walk_lift_to_G_support {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u v : S} (W : H.Walk u v)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2)) :
    (walk_lift_to_G val W h_valid).support = W.support.map val := by
  induction W with
  | nil => rfl
  | cons _ _ ih => exact congrArg (List.cons _) (ih _)

@[simp]
lemma walk_lift_to_G_edges {V S : Type*} {G : SimpleGraph V} (val : S → V)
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


lemma walk_lift_to_G_isCycle {V S : Type*} {G : SimpleGraph V} (val : S → V)
    {H : SimpleGraph S} {u : S} (W : H.Walk u u)
    (hval_inj : ∀ x ∈ W.support, ∀ y ∈ W.support, val x = val y → x = y)
    (h_valid : ∀ d ∈ W.darts, G.Adj (val d.toProd.1) (val d.toProd.2))
    (hW_cycle : W.IsCycle) :
    (walk_lift_to_G val W h_valid).IsCycle := by
  constructor
  · -- 1. IsCircuit
    constructor
    · -- a. isTrail
      rw [SimpleGraph.Walk.isTrail_def, walk_lift_to_G_edges]
      apply List.Nodup.map_on _ hW_cycle.edges_nodup
      intro e1 he1 e2 he2 heq
      induction e1 using Sym2.ind with | _ a b =>
      induction e2 using Sym2.ind with | _ c d =>
      have ha : a ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges W he1
      have hb : b ∈ W.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges W he1
      have hc : c ∈ W.support := SimpleGraph.Walk.fst_mem_support_of_mem_edges W he2
      have hd : d ∈ W.support := SimpleGraph.Walk.snd_mem_support_of_mem_edges W he2
      change s(val a, val b) = s(val c, val d) at heq
      rw [Sym2.eq_iff] at heq ⊢
      rcases heq with ⟨hac, hbd⟩ | ⟨had, hbc⟩
      · left; exact ⟨hval_inj a ha c hc hac, hval_inj b hb d hd hbd⟩
      · right; exact ⟨hval_inj a ha d hd had, hval_inj b hb c hc hbc⟩

    · -- b. ne_nil
      intro h_nil
      have h_zero : (walk_lift_to_G val W h_valid).length = 0 := by rw [h_nil]; rfl
      rw [walk_lift_to_G_length] at h_zero
      have h_W_nil : W = SimpleGraph.Walk.nil := by
        match W with
        | SimpleGraph.Walk.nil => rfl
        | SimpleGraph.Walk.cons _ _ => contradiction
      exact hW_cycle.ne_nil h_W_nil

  · -- 2. support_nodup
    rw [walk_lift_to_G_support_tail]
    apply List.Nodup.map_on _ hW_cycle.support_nodup
    intro x hx y hy heq
    have hx_supp : x ∈ W.support := List.mem_of_mem_tail hx
    have hy_supp : y ∈ W.support := List.mem_of_mem_tail hy
    exact hval_inj x hx_supp y hy_supp heq

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (u v : V)
/-- The physical data extracted from splitting a cycle. -/
structure CycleSplit {G : SimpleGraph V} {root : V} (cycle : G.Walk root root) (u v : V) where
  w1 : G.Walk u v
  w2 : G.Walk u v
  hp1 : w1.IsPath
  hp2 : w2.IsPath
  hd12 : ∀ x ∈ w1.support, x ∈ w2.support → x = u ∨ x = v
  h_subset : ∀ x, x ∈ w1.support ∨ x ∈ w2.support → x ∈ cycle.support
  length_sum : cycle.length = w1.length + w2.length
  darts_mem : ∀ d ∈ cycle.darts, d.edge ∈ w1.edges ∨ d.edge ∈ w2.edges


/-- A cycle can always be split into two internally disjoint paths
    between any two distinct vertices on the cycle. -/
noncomputable def cycle_split {G : SimpleGraph V} {root : V} (cycle : G.Walk root root)
    (h_cycle : cycle.IsCycle) (u v : V) (hu : u ∈ cycle.support) (hv : v ∈ cycle.support)
    (h_uv : u ≠ v) :
    CycleSplit cycle u v := by
  classical

  let rotated := cycle.rotate u hu

  have h_rot_cycle : rotated.IsCycle := h_cycle.rotate hu

  have hv_rot : v ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]
    exact hv

  let w1 := rotated.takeUntil v hv_rot
  let w2_raw := rotated.dropUntil v hv_rot
  let w2 := w2_raw.reverse

  have hp1 : w1.IsPath := by
    exact h_rot_cycle.isPath_takeUntil hv_rot

  have hp2 : w2.IsPath := by
    dsimp [w2, w2_raw]
    have hc := h_rot_cycle.reverse
    rw [← SimpleGraph.Walk.take_spec rotated hv_rot,
        SimpleGraph.Walk.reverse_append] at hc
    exact hc.isPath_of_append_left
      (SimpleGraph.Walk.not_nil_of_ne h_uv.symm)

  refine
    { w1 := w1
      w2 := w2
      hp1 := hp1
      hp2 := hp2
      hd12 := ?_
      h_subset := ?_
      length_sum := ?_
      darts_mem := ?_ }

  · intro x hx1 hx2
    by_cases hxu : x = u
    · exact Or.inl hxu
    · by_cases hxv : x = v
      · exact Or.inr hxv
      · have hx2_raw : x ∈ w2_raw.support := by
          simpa [w2] using hx2

        have hnodup :
            (w1.support.tail ++ w2_raw.support.tail).Nodup := by
          have h := h_rot_cycle.support_nodup
          rw [← SimpleGraph.Walk.take_spec rotated hv_rot] at h
          rw [SimpleGraph.Walk.support_append] at h
          simpa [w1, w2_raw] using h

        have hdisj :
            w1.support.tail.Disjoint w2_raw.support.tail :=
          List.disjoint_of_nodup_append hnodup

        have hx1_tail : x ∈ w1.support.tail := by
          have hs : w1.support ≠ [] := w1.support_ne_nil
          obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hs
          rw [has] at hx1 ⊢
          have ha : a = u := by
            simpa [has] using w1.head_support
          simp [ha, hxu] at hx1
          exact hx1

        have hx2_tail : x ∈ w2_raw.support.tail := by
          have hs : w2_raw.support ≠ [] := w2_raw.support_ne_nil
          obtain ⟨a, as, has⟩ := List.exists_cons_of_ne_nil hs
          rw [has] at hx2_raw ⊢
          have ha : a = v := by
            simpa [has] using w2_raw.head_support
          simp [ha, hxv] at hx2_raw
          exact hx2_raw

        exact False.elim (hdisj hx1_tail hx2_tail)

  · intro x hx
    rcases hx with hx1 | hx2
    · have hx_rot :=
        SimpleGraph.Walk.support_takeUntil_subset_support rotated hv_rot hx1
      rw [SimpleGraph.Walk.mem_support_rotate_iff] at hx_rot
      exact hx_rot
    · have hx_raw : x ∈ w2_raw.support := by
        simpa [w2] using hx2
      have hx_rot :=
        SimpleGraph.Walk.support_dropUntil_subset_support rotated hv_rot hx_raw
      rw [SimpleGraph.Walk.mem_support_rotate_iff] at hx_rot
      exact hx_rot

  · -- length_sum
    have h_take := SimpleGraph.Walk.take_spec rotated hv_rot
    have h_len_rot : rotated.length = w1.length + w2.length := by
      have h_len_append := congrArg SimpleGraph.Walk.length h_take.symm
      rw [SimpleGraph.Walk.length_append] at h_len_append
      dsimp [w1, w2, w2_raw]
      rw [SimpleGraph.Walk.length_reverse]
      exact h_len_append
    have h_cycle_rot_len : cycle.length = rotated.length := by
      dsimp [rotated, SimpleGraph.Walk.rotate]
      rw [SimpleGraph.Walk.length_append, add_comm]
      have h_rot_take := SimpleGraph.Walk.take_spec cycle hu
      have h_rot_len := congrArg SimpleGraph.Walk.length h_rot_take
      rw [SimpleGraph.Walk.length_append] at h_rot_len
      exact h_rot_len.symm
    rw [h_cycle_rot_len, h_len_rot]

  · -- darts_mem
    intro d hd
    have hd_edge : d.edge ∈ cycle.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    have h_cycle_take := SimpleGraph.Walk.take_spec cycle hu
    have h_cycle_edges : cycle.edges =
        (cycle.takeUntil u hu).edges ++ (cycle.dropUntil u hu).edges := by
      have h := congrArg SimpleGraph.Walk.edges h_cycle_take.symm
      rw [SimpleGraph.Walk.edges_append] at h
      exact h
    have h_rot_edges : rotated.edges =
        (cycle.dropUntil u hu).edges ++ (cycle.takeUntil u hu).edges := by
      dsimp [rotated, SimpleGraph.Walk.rotate]
      rw [SimpleGraph.Walk.edges_append]
    have hd_rot : d.edge ∈ rotated.edges := by
      rw [h_cycle_edges, List.mem_append] at hd_edge
      rw [h_rot_edges, List.mem_append]
      exact hd_edge.symm
    have h_take_rot := SimpleGraph.Walk.take_spec rotated hv_rot
    have h_rot_split : rotated.edges = w1.edges ++ w2_raw.edges := by
      have h := congrArg SimpleGraph.Walk.edges h_take_rot.symm
      rw [SimpleGraph.Walk.edges_append] at h
      exact h
    rw [h_rot_split, List.mem_append] at hd_rot
    rcases hd_rot with h1 | h2
    · exact Or.inl h1
    · right
      dsimp [w2]
      rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
      exact h2

lemma dart_fst_mem_support_native {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) : d.toProd.1 ∈ p.support := by
  induction p with
  | nil => cases hd
  | cons h_adj p_tail ih =>
    -- Using Lean 4's native structured cases on the List.Mem inductive type
    cases hd with
    | head =>
      exact SimpleGraph.Walk.start_mem_support _
    | tail _ hd_tail =>
      exact List.mem_cons_of_mem _ (ih hd_tail)


lemma dart_snd_mem_support_native {V : Type*} {H : SimpleGraph V} {u v : V}
    (p : H.Walk u v) (d : H.Dart) (hd : d ∈ p.darts) : d.toProd.2 ∈ p.support := by
  induction p with
  | nil => cases hd
  | cons h_adj p_tail ih =>
    cases hd with
    | head =>
      exact List.mem_cons_of_mem _ p_tail.start_mem_support
    | tail _ hd_tail =>
      exact List.mem_cons_of_mem _ (ih hd_tail)

/-- If a path from `u` to `v` uses the edge `{u, v}` directly, it must be *only*
    that edge — nodup support rules out the edge appearing anywhere but as the
    sole step, and rules out anything coming after it. -/
lemma _root_.SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints
    {V' : Type*} {G' : SimpleGraph V'}
    {u v : V'} {p : G'.Walk u v} (hp : p.IsPath) (he : s(u, v) ∈ p.edges) :
    p.length = 1 := by
  cases p with
  | nil => simp [SimpleGraph.Walk.edges_nil] at he
  | cons h_adj p_tail =>
    rw [SimpleGraph.Walk.edges_cons, List.mem_cons] at he
    rcases he with h_first | h_rest
    · -- The very first edge is `s(u,v)` itself: forces the middle vertex to be `v`.
      rcases Sym2.eq_iff.mp h_first with ⟨-, rfl⟩ | ⟨hu, -⟩
      · -- `p_tail : G'.Walk v v` must be nil, else `v` repeats in the support.
        have h_support_eq := SimpleGraph.Walk.support_cons h_adj p_tail
        have h_nodup := hp.support_nodup
        rw [h_support_eq, List.nodup_cons] at h_nodup
        have h_tail_nil : p_tail = SimpleGraph.Walk.nil := by
          cases p_tail with
          | nil => rfl
          | cons h_adj' p_tail' =>
            exfalso
            have hv_mem := SimpleGraph.Walk.end_mem_support p_tail'
            have h_support_eq' := SimpleGraph.Walk.support_cons h_adj' p_tail'
            rw [h_support_eq', List.nodup_cons] at h_nodup
            exact h_nodup.2.1 hv_mem
        rw [h_tail_nil]; rfl
      · exact absurd hu h_adj.ne
    · -- The edge occurs later: then `u` reappears in `p_tail.support`, contradicting nodup.
      exfalso
      obtain ⟨d, hd_mem, hd_edge⟩ := List.mem_map.mp h_rest
      have hd_pair : s(d.toProd.1, d.toProd.2) = s(u, v) := by
        show d.edge = s(u, v); rw [hd_edge]
      have hu_or : d.toProd.1 = u ∨ d.toProd.2 = u := by
        rcases Sym2.eq_iff.mp hd_pair with ⟨h1, -⟩ | ⟨-, h2⟩
        · exact Or.inl h1
        · exact Or.inr h2
      have hu_mem : u ∈ p_tail.support := by
        rcases hu_or with h1 | h2
        · exact h1 ▸ dart_fst_mem_support_native p_tail d hd_mem
        · exact h2 ▸ dart_snd_mem_support_native p_tail d hd_mem
      have h_support_eq := SimpleGraph.Walk.support_cons h_adj p_tail
      have h_nodup := hp.support_nodup
      rw [h_support_eq, List.nodup_cons] at h_nodup
      exact h_nodup.1 hu_mem

/-- Generic cycle surgery: in ANY graph H where a cycle of length 2^k contains
    the edge s(a, b), the cycle decomposes into that edge and an a–b path of
    length 2^k - 1 avoiding the edge s(a, b). -/
lemma cycle_split_at_edge_generic
    {α : Type*} [DecidableEq α] (H : SimpleGraph α)
    {a b : α} (hab : a ≠ b)
    (k : ℕ) (_hk : 1 ≤ k)
    (C : H.Walk a a)
    (hC_cycle : C.IsCycle)
    (hC_len : C.length = 2 ^ k)
    (h_contains_edge : s(a, b) ∈ C.edges) :
    ∃ (w_rem : H.Walk a b),
      w_rem.IsPath ∧
      w_rem.length = 2 ^ k - 1 ∧
      s(a, b) ∉ w_rem.edges := by
  classical
  have ha_mem : a ∈ C.support := C.start_mem_support
  have hb_mem : b ∈ C.support :=
    SimpleGraph.Walk.snd_mem_support_of_mem_edges C h_contains_edge

  let split := cycle_split C hC_cycle a b ha_mem hb_mem hab
  obtain ⟨d₀, hd₀_mem, hd₀_edge⟩ := List.mem_map.mp h_contains_edge
  have hd₀_in := split.darts_mem d₀ hd₀_mem

  rcases hd₀_in with hd₀_w1 | hd₀_w2
  · rw [hd₀_edge] at hd₀_w1
    have h1_len : split.w1.length = 1 :=
      SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp1 hd₀_w1
    refine ⟨split.w2, split.hp2, ?_, ?_⟩
    · have := split.length_sum
      rw [hC_len, h1_len] at this
      omega
    · intro h_mem
      have h2_len : split.w2.length = 1 :=
        SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp2 h_mem
      have h_sum := split.length_sum
      rw [hC_len, h1_len, h2_len] at h_sum
      have hC_ge_3 := hC_cycle.three_le_length
      rw [hC_len] at hC_ge_3
      omega
  · rw [hd₀_edge] at hd₀_w2
    have h2_len : split.w2.length = 1 :=
      SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp2 hd₀_w2
    refine ⟨split.w1, split.hp1, ?_, ?_⟩
    · have := split.length_sum
      rw [hC_len, h2_len] at this
      omega
    · intro h_mem
      have h1_len : split.w1.length = 1 :=
        SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp1 h_mem
      have h_sum := split.length_sum
      rw [hC_len, h1_len, h2_len] at h_sum
      have hC_ge_3 := hC_cycle.three_le_length
      rw [hC_len] at hC_ge_3
      omega


end DavidNohejl.Erdos.EP64
