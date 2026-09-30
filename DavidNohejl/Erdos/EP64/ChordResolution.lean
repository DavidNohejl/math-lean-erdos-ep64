import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic
import DavidNohejl.Erdos.EP64.Gadget
import DavidNohejl.Erdos.EP64.Walks
import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open SimpleGraph
open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

lemma cycle_split_w1_edges_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {root : V} {C : G.Walk root root} (hC : C.IsCycle) {a b : V}
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∀ e ∈ (cycle_split C hC a b ha hb hab).w1.edges, e ∈ C.edges := by
  intro e he
  let rotated := C.rotate a ha
  have hv_rot : b ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]
    exact hb
  -- w1 is rotated.takeUntil b hv_rot
  have h_take := SimpleGraph.Walk.take_spec rotated hv_rot
  have h_edges_rot : rotated.edges = (rotated.takeUntil b hv_rot).edges ++ (rotated.dropUntil b hv_rot).edges := by
    have h := congrArg SimpleGraph.Walk.edges h_take.symm
    rw [SimpleGraph.Walk.edges_append] at h
    exact h
  have he_rot : e ∈ rotated.edges := by
    rw [h_edges_rot, List.mem_append]
    exact Or.inl he
  -- Edges of rotated walk are a permutation of C.edges
  dsimp [rotated, SimpleGraph.Walk.rotate] at he_rot
  rw [SimpleGraph.Walk.edges_append, List.mem_append, or_comm] at he_rot
  have h_C_take := SimpleGraph.Walk.take_spec C ha
  have h_C_edges := congrArg SimpleGraph.Walk.edges h_C_take.symm
  rw [SimpleGraph.Walk.edges_append] at h_C_edges
  rw [h_C_edges, List.mem_append]
  exact he_rot

lemma cycle_split_w2_edges_subset {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {root : V} {C : G.Walk root root} (hC : C.IsCycle) {a b : V}
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∀ e ∈ (cycle_split C hC a b ha hb hab).w2.edges, e ∈ C.edges := by
  intro e he
  let rotated := C.rotate a ha
  have hv_rot : b ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]
    exact hb
  -- w2 is (rotated.dropUntil b hv_rot).reverse
  dsimp [cycle_split] at he
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at he
  have h_take := SimpleGraph.Walk.take_spec rotated hv_rot
  have h_edges_rot : rotated.edges = (rotated.takeUntil b hv_rot).edges ++ (rotated.dropUntil b hv_rot).edges := by
    have h := congrArg SimpleGraph.Walk.edges h_take.symm
    rw [SimpleGraph.Walk.edges_append] at h
    exact h
  have he_rot : e ∈ rotated.edges := by
    rw [h_edges_rot, List.mem_append]
    exact Or.inr he
  dsimp [rotated, SimpleGraph.Walk.rotate] at he_rot
  rw [SimpleGraph.Walk.edges_append, List.mem_append, or_comm] at he_rot
  have h_C_take := SimpleGraph.Walk.take_spec C ha
  have h_C_edges := congrArg SimpleGraph.Walk.edges h_C_take.symm
  rw [SimpleGraph.Walk.edges_append] at h_C_edges
  rw [h_C_edges, List.mem_append]
  exact he_rot

lemma cycle_split_edges_complete {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {root : V} {C : G.Walk root root} (hC : C.IsCycle) (a b : V)
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∀ e ∈ C.edges, e ∈ (cycle_split C hC a b ha hb hab).w1.edges ∨
                    e ∈ (cycle_split C hC a b ha hb hab).w2.edges := by
  intro e he
  let rotated := C.rotate a ha
  have hv_rot : b ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hb
  have h_take := SimpleGraph.Walk.take_spec rotated hv_rot
  have h_edges_rot :
      rotated.edges = (rotated.takeUntil b hv_rot).edges ++ (rotated.dropUntil b hv_rot).edges := by
    have h := congrArg SimpleGraph.Walk.edges h_take.symm
    rwa [SimpleGraph.Walk.edges_append] at h
  have he_rot : e ∈ rotated.edges := by
    dsimp [rotated, SimpleGraph.Walk.rotate]
    rw [SimpleGraph.Walk.edges_append, List.mem_append, or_comm]
    have h_C_take := SimpleGraph.Walk.take_spec C ha
    have h_C_edges := congrArg SimpleGraph.Walk.edges h_C_take.symm
    rw [SimpleGraph.Walk.edges_append] at h_C_edges
    rw [h_C_edges, List.mem_append] at he
    exact he
  rw [h_edges_rot, List.mem_append] at he_rot
  rcases he_rot with he_w1 | he_w2
  · left; exact he_w1
  · right
    dsimp [cycle_split]
    rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    exact he_w2

lemma cycle_split_w1_support_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {root : V} {C : G.Walk root root} (hC : C.IsCycle) {a b : V}
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∀ v ∈ (cycle_split C hC a b ha hb hab).w1.support, v ∈ C.support := by
  intro v hv
  let rotated := C.rotate a ha
  have hv_rot : b ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hb
  have hv_in_rotated : v ∈ rotated.support :=
    SimpleGraph.Walk.support_takeUntil_subset rotated hv_rot hv
  rwa [SimpleGraph.Walk.mem_support_rotate_iff] at hv_in_rotated

lemma cycle_split_w2_support_subset {V : Type*} [DecidableEq V] {G : SimpleGraph V}
    {root : V} {C : G.Walk root root} (hC : C.IsCycle) {a b : V}
    (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b) :
    ∀ v ∈ (cycle_split C hC a b ha hb hab).w2.support, v ∈ C.support := by
  intro v hv
  let rotated := C.rotate a ha
  have hv_rot : b ∈ rotated.support := by
    rw [SimpleGraph.Walk.mem_support_rotate_iff]; exact hb
  dsimp [cycle_split] at hv
  rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at hv
  have hv_in_rotated : v ∈ rotated.support :=
    SimpleGraph.Walk.support_dropUntil_subset rotated hv_rot hv
  rwa [SimpleGraph.Walk.mem_support_rotate_iff] at hv_in_rotated



lemma cycle_split_at_edge_generic
    {α : Type*} [DecidableEq α] [Fintype α] (H : SimpleGraph α)
    {a b : α} (hab : a ≠ b)
    (k : ℕ) (_hk : 1 ≤ k)
    (C : H.Walk a a)
    (hC_cycle : C.IsCycle)
    (hC_len : C.length = 2 ^ k)
    (h_contains_edge : s(a, b) ∈ C.edges) :
    ∃ (w_rem : H.Walk a b),
      w_rem.IsPath ∧
      w_rem.length = 2 ^ k - 1 ∧
      s(a, b) ∉ w_rem.edges ∧
      (∀ e ∈ C.edges, e = s(a, b) ∨ e ∈ w_rem.edges) ∧
      (∀ e ∈ w_rem.edges, e ∈ C.edges) ∧
      (∀ v ∈ w_rem.support, v ∈ C.support) := by
  classical
  have ha_mem : a ∈ C.support := C.start_mem_support
  have hb_mem : b ∈ C.support :=
    SimpleGraph.Walk.snd_mem_support_of_mem_edges C h_contains_edge

  let split := cycle_split C hC_cycle a b ha_mem hb_mem hab
  obtain ⟨d₀, hd₀_mem, hd₀_edge⟩ := List.mem_map.mp h_contains_edge
  have hd₀_in := split.darts_mem d₀ hd₀_mem
  have h_complete := cycle_split_edges_complete hC_cycle a b ha_mem hb_mem hab

  -- A length-1 path has exactly one edge.
  have h_len1_unique : ∀ {x y : α} (w : H.Walk x y), w.length = 1 →
      ∀ e ∈ w.edges, ∀ e' ∈ w.edges, e = e' := by
    intro x y w hlen e he e' he'
    cases w with
    | nil => simp [SimpleGraph.Walk.length] at hlen
    | cons hadj t =>
      cases t with
      | nil =>
        simp only [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
          List.mem_singleton] at he he'
        rw [he, he']
      | cons hadj2 t2 =>
        simp [SimpleGraph.Walk.length] at hlen

  rcases hd₀_in with hd₀_w1 | hd₀_w2
  · rw [hd₀_edge] at hd₀_w1
    have h1_len : split.w1.length = 1 :=
      SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp1 hd₀_w1
    refine ⟨split.w2, split.hp2, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro e he
      rcases h_complete e he with he_w1 | he_w2
      · left; exact h_len1_unique split.w1 h1_len e he_w1 (s(a, b)) hd₀_w1
      · right; exact he_w2
    · exact cycle_split_w2_edges_subset hC_cycle ha_mem hb_mem hab
    · exact cycle_split_w2_support_subset hC_cycle ha_mem hb_mem hab
  · rw [hd₀_edge] at hd₀_w2
    have h2_len : split.w2.length = 1 :=
      SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints split.hp2 hd₀_w2
    refine ⟨split.w1, split.hp1, ?_, ?_, ?_, ?_, ?_⟩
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
    · intro e he
      rcases h_complete e he with he_w1 | he_w2
      · right; exact he_w1
      · left; exact h_len1_unique split.w2 h2_len e he_w2 (s(a, b)) hd₀_w2
    · exact cycle_split_w1_edges_subset hC_cycle ha_mem hb_mem hab
    · exact cycle_split_w1_support_subset hC_cycle ha_mem hb_mem hab

set_option linter.unusedSectionVars false
/-- Chord Resolution Lemma:
    If a dyadic cycle C contains e = s(u, v) and has a chord c = s(a, b),
    then G \ {e} contains an edge-avoiding cycle C₂ of strictly smaller length. -/
theorem chord_resolution_with_ep64
    (u v : V) (hadj : G.Adj u v)
    {root : V} (C : G.Walk root root) (hC_cycle : C.IsCycle)
    (k : ℕ) (hC_len : C.length = 2 ^ k)
    (h_contains_e : s(u, v) ∈ C.edges)
    (a b : V) (ha : a ∈ C.support) (hb : b ∈ C.support) (hab : a ≠ b)
    (h_chord : G.Adj a b)
    (h_chord_not_C : s(a, b) ∉ C.edges) :
    ∃ (L₂ : ℕ), 3 ≤ L₂ ∧ L₂ < 2 ^ k ∧
      ∃ (C₂ : (G.deleteEdges {s(u, v)}).Walk a a), C₂.IsCycle ∧ C₂.length = L₂ := by
  classical

  let split := cycle_split C hC_cycle a b ha hb hab

  have hw1_len_pos : 1 ≤ split.w1.length := by
    by_contra! h_zero
    have h_len0 : split.w1.length = 0 := by omega
    exact hab (split.w1.eq_of_length_eq_zero h_len0)

  have hw2_len_pos : 1 ≤ split.w2.length := by
    by_contra! h_zero
    have h_len0 : split.w2.length = 0 := by omega
    exact hab (split.w2.eq_of_length_eq_zero h_len0)

  have hw1_len_ne1 : split.w1.length ≠ 1 := by
    intro h1
    have h_edge : s(a, b) ∈ split.w1.edges := by
      cases h_w1 : split.w1 with
      | nil =>
        have : split.w1.length = 0 := by rw [h_w1]; rfl
        omega
      | cons hadj_step tail =>
        cases h_tail : tail with
        | nil =>
          have h_edges_eq : (Walk.cons hadj_step Walk.nil).edges = [s(a, b)] := by
            simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
          rw [h_edges_eq]
          exact List.mem_singleton_self _
        | cons hadj2 tail2 =>
          have h_len : 2 ≤ split.w1.length := by
            rw [h_w1, h_tail]
            dsimp [SimpleGraph.Walk.length]
            omega
          omega
    have h_in_C : s(a, b) ∈ C.edges :=
      cycle_split_w1_edges_subset hC_cycle ha hb hab (s(a, b)) h_edge
    exact h_chord_not_C h_in_C

  have hw2_len_ne1 : split.w2.length ≠ 1 := by
    intro h1
    have h_edge : s(a, b) ∈ split.w2.edges := by
      cases h_w2 : split.w2 with
      | nil =>
        have : split.w2.length = 0 := by rw [h_w2]; rfl
        omega
      | cons hadj_step tail =>
        cases h_tail : tail with
        | nil =>
          have h_edges_eq : (Walk.cons hadj_step Walk.nil).edges = [s(a, b)] := by
            simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
          rw [h_edges_eq]
          exact List.mem_singleton_self _
        | cons hadj2 tail2 =>
          have h_len : 2 ≤ split.w2.length := by
            rw [h_w2, h_tail]
            dsimp [SimpleGraph.Walk.length]
            omega
          omega
    have h_in_C : s(a, b) ∈ C.edges :=
      cycle_split_w2_edges_subset hC_cycle ha hb hab (s(a, b)) h_edge
    exact h_chord_not_C h_in_C

  have hw1_len_ge2 : 2 ≤ split.w1.length := by omega
  have hw2_len_ge2 : 2 ≤ split.w2.length := by omega

  obtain ⟨d_e, hd_e_mem, hd_e_edge⟩ := List.mem_map.mp h_contains_e
  have hd_in := split.darts_mem d_e hd_e_mem
  rw [hd_e_edge] at hd_in

  have h_w_choice : ∃ (w_avoid : G.Walk a b),
      w_avoid.IsPath ∧
      w_avoid.length + 1 < 2 ^ k ∧
      2 ≤ w_avoid.length ∧
      s(u, v) ∉ w_avoid.edges ∧
      (∀ e ∈ w_avoid.edges, e ∈ C.edges) := by
    rcases hd_in with he_in_w1 | he_in_w2
    · refine ⟨split.w2, split.hp2, ?_, hw2_len_ge2, ?_, ?_⟩
      · have h_sum := split.length_sum
        rw [hC_len] at h_sum
        omega
      · intro he_in_w2
        have hu_w1 : u ∈ split.w1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges split.w1 he_in_w1
        have hv_w1 : v ∈ split.w1.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges split.w1 he_in_w1
        have hu_w2 : u ∈ split.w2.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges split.w2 he_in_w2
        have hv_w2 : v ∈ split.w2.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges split.w2 he_in_w2
        have hu_ab : u = a ∨ u = b := split.hd12 u hu_w1 hu_w2
        have hv_ab : v = a ∨ v = b := split.hd12 v hv_w1 hv_w2
        have h_edge_eq : s(u, v) = s(a, b) := by
          have h_uv_ne : u ≠ v := hadj.ne
          rw [Sym2.eq_iff]
          rcases hu_ab with rfl | rfl
          · rcases hv_ab with rfl | rfl
            · exact False.elim (h_uv_ne rfl)
            · left; exact ⟨rfl, rfl⟩
          · rcases hv_ab with rfl | rfl
            · right; exact ⟨rfl, rfl⟩
            · exact False.elim (h_uv_ne rfl)
        have h_in_C : s(u, v) ∈ C.edges := h_contains_e
        rw [h_edge_eq] at h_in_C
        exact h_chord_not_C h_in_C
      · exact cycle_split_w2_edges_subset hC_cycle ha hb hab
    · refine ⟨split.w1, split.hp1, ?_, hw1_len_ge2, ?_, ?_⟩
      · have h_sum := split.length_sum
        rw [hC_len] at h_sum
        omega
      · intro he_in_w1
        have hu_w1 : u ∈ split.w1.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges split.w1 he_in_w1
        have hv_w1 : v ∈ split.w1.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges split.w1 he_in_w1
        have hu_w2 : u ∈ split.w2.support :=
          SimpleGraph.Walk.fst_mem_support_of_mem_edges split.w2 he_in_w2
        have hv_w2 : v ∈ split.w2.support :=
          SimpleGraph.Walk.snd_mem_support_of_mem_edges split.w2 he_in_w2
        have hu_ab : u = a ∨ u = b := split.hd12 u hu_w1 hu_w2
        have hv_ab : v = a ∨ v = b := split.hd12 v hv_w1 hv_w2
        have h_edge_eq : s(u, v) = s(a, b) := by
          have h_uv_ne : u ≠ v := hadj.ne
          rw [Sym2.eq_iff]
          rcases hu_ab with rfl | rfl
          · rcases hv_ab with rfl | rfl
            · exact False.elim (h_uv_ne rfl)
            · left; exact ⟨rfl, rfl⟩
          · rcases hv_ab with rfl | rfl
            · right; exact ⟨rfl, rfl⟩
            · exact False.elim (h_uv_ne rfl)
        have h_in_C : s(u, v) ∈ C.edges := h_contains_e
        rw [h_edge_eq] at h_in_C
        exact h_chord_not_C h_in_C
      · exact cycle_split_w1_edges_subset hC_cycle ha hb hab

  obtain ⟨w_avoid, hw_path, h_len_lt, h_len_ge2, h_no_e, hw_edges_sub⟩ := h_w_choice

  have hadj_del : (G.deleteEdges {s(u, v)}).Adj b a := by
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨h_chord.symm, ?_⟩
    intro h_eq
    rw [Set.mem_singleton_iff, Sym2.eq_iff] at h_eq
    rcases h_eq with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [Sym2.eq_swap] at h_contains_e
      exact h_chord_not_C h_contains_e
    · exact h_chord_not_C h_contains_e

  have h_valid : ∀ d ∈ w_avoid.darts, (G.deleteEdges {s(u, v)}).Adj d.toProd.1 d.toProd.2 := by
    intro d hd
    rw [SimpleGraph.deleteEdges_adj]
    refine ⟨d.adj, ?_⟩
    intro hd_del
    rw [Set.mem_singleton_iff] at hd_del
    have hd_edge_mem : d.edge ∈ w_avoid.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hd_pair : d.edge = s(u, v) := hd_del
    rw [hd_pair] at hd_edge_mem
    exact h_no_e hd_edge_mem

  let w_del : (G.deleteEdges {s(u, v)}).Walk a b :=
    walk_lift_to_G id w_avoid (fun d hd => h_valid d hd)

  have hw_del_len : w_del.length = w_avoid.length :=
    walk_lift_to_G_length id w_avoid _

  let C₂ : (G.deleteEdges {s(u, v)}).Walk a a :=
    w_del.concat hadj_del

  have hC₂_len : C₂.length = w_avoid.length + 1 := by
    dsimp [C₂]
    rw [SimpleGraph.Walk.length_concat, hw_del_len]

  refine ⟨w_avoid.length + 1, by omega, h_len_lt, C₂, ?_, hC₂_len⟩

  constructor
  · constructor
    · dsimp [C₂]
      rw [SimpleGraph.Walk.isTrail_def, SimpleGraph.Walk.edges_concat, List.nodup_concat]
      refine ⟨?_, ?_⟩
      · intro h_mem
        have h_orig : s(b, a) ∈ w_avoid.edges := by
          have h_lift_edges := walk_lift_to_G_edges id w_avoid (fun d hd => h_valid d hd)
          simp only [id_eq, Sym2.map_id, List.map_id] at h_lift_edges
          rwa [← h_lift_edges]
        have h_ba : (s(b, a) : Sym2 V) = s(a, b) := Sym2.eq_swap
        rw [h_ba] at h_orig
        have h_in_C : s(a, b) ∈ C.edges := hw_edges_sub (s(a, b)) h_orig
        exact h_chord_not_C h_in_C
      · have h_lift_edges := walk_lift_to_G_edges id w_avoid (fun d hd => h_valid d hd)
        simp only [id_eq, Sym2.map_id, List.map_id] at h_lift_edges
        rw [h_lift_edges]
        exact hw_path.edges_nodup
    · intro h_nil
      have h_len0 : C₂.length = 0 := by rw [h_nil]; rfl
      rw [hC₂_len] at h_len0
      omega
  · dsimp [C₂]
    rw [SimpleGraph.Walk.support_concat]
    have h_sup : w_del.support = w_avoid.support := by
      have h := walk_lift_to_G_support id w_avoid (fun d hd => h_valid d hd)
      simp only [id_eq, List.map_id] at h
      exact h
    rw [h_sup]
    cases w_avoid with
    | nil =>
      -- Length of nil is 0, contradicting h_len_ge2 : 2 ≤ w_avoid.length
      dsimp [SimpleGraph.Walk.length] at h_len_ge2
      omega
    | cons hadj_step w_tail =>
      rw [SimpleGraph.Walk.support_cons]
      dsimp [List.tail]
      rw [List.nodup_append]
      have h_nodup := hw_path.support_nodup
      rw [SimpleGraph.Walk.support_cons, List.nodup_cons] at h_nodup
      refine ⟨h_nodup.2, List.nodup_singleton _, ?_⟩
      intro z hz_tail t ht hzt
      rw [List.mem_singleton] at ht
      subst ht hzt
      exact h_nodup.1 hz_tail


set_option linter.unusedSectionVars false in
/-- Cutting a path across a chord `a`–`b` (with `a` occurring before `b`) produces a
    strictly shorter path with the same endpoints, staying inside `s`. -/
lemma chord_gives_shortcut {V : Type*} [DecidableEq V]
    (G : SimpleGraph V) {s : Set V} {p q : V}
    (w : G.Walk p q) (hpath : w.IsPath)
    (hsupp : ∀ x ∈ w.support, x ∈ s)
    (a b : V) (ha : a ∈ w.support) (hb : b ∈ w.support)
    (hlt : w.support.idxOf a < w.support.idxOf b)
    (hadj : G.Adj a b) (hne_edge : s(a, b) ∉ w.edges) :
    ∃ w2 : G.Walk p q, w2.IsPath ∧ (∀ x ∈ w2.support, x ∈ s) ∧ w2.length < w.length := by
  classical

  let w1 : G.Walk p a := w.takeUntil a ha
  let w3 : G.Walk b q := w.dropUntil b hb
  let edge : G.Walk a b :=
    SimpleGraph.Walk.cons hadj SimpleGraph.Walk.nil
  let w2 : G.Walk p q :=
    w1.append (edge.append w3)

  have h_take_spec := w.take_spec ha
  have h_take_spec_b := w.take_spec hb

  -- Shared support-splitting facts, reused by all three goals.
  have h_w_split : w.support = w1.support ++ (w.dropUntil a ha).support.tail := by
    have h := congrArg SimpleGraph.Walk.support h_take_spec.symm
    rw [SimpleGraph.Walk.support_append] at h
    exact h

  have h_b_split :
      w.support = (w.takeUntil b hb).support ++ w3.support.tail := by
    have h := congrArg SimpleGraph.Walk.support h_take_spec_b.symm
    rw [SimpleGraph.Walk.support_append] at h
    exact h

  have htake_a_len : w1.length = w.support.idxOf a := by
    dsimp [w1]
    rw [SimpleGraph.Walk.length_takeUntil]

  have htake_b_len : (w.takeUntil b hb).length = w.support.idxOf b := by
    rw [SimpleGraph.Walk.length_takeUntil]

  have htake_a_len' : w1.support.length = w.support.idxOf a + 1 := by
    rw [SimpleGraph.Walk.length_support, htake_a_len]

  have htake_b_len' : (w.takeUntil b hb).support.length = w.support.idxOf b + 1 := by
    rw [SimpleGraph.Walk.length_support, htake_b_len]

  have hb_not_w1 : b ∉ w1.support := by
    intro hb1
    have hidx_b : w1.support.idxOf b < w1.support.length :=
      List.idxOf_lt_length_iff.mpr hb1
    have hidx_ab : w.support.idxOf b = w1.support.idxOf b := by
      rw [h_w_split]
      exact List.idxOf_append_of_mem hb1
    rw [htake_a_len'] at hidx_b
    omega

  have hXb_split_nodup :
      ((w.takeUntil b hb).support ++ w3.support.tail).Nodup :=
    h_b_split ▸ hpath.support_nodup

  have hXb_disj_C : (w.takeUntil b hb).support.Disjoint w3.support.tail := by
    rw [List.disjoint_iff_ne]
    exact (List.nodup_append.mp hXb_split_nodup).2.2

  have hb_in_Xb : b ∈ (w.takeUntil b hb).support :=
    SimpleGraph.Walk.end_mem_support (w.takeUntil b hb)

  have hb_notin_C : b ∉ w3.support.tail := hXb_disj_C hb_in_Xb

  have hC_nodup : w3.support.tail.Nodup :=
    (List.nodup_append.mp hXb_split_nodup).2.1

  have hA_split_nodup :
      (w1.support ++ (w.dropUntil a ha).support.tail).Nodup :=
    h_w_split ▸ hpath.support_nodup

  have hA_nodup : w1.support.Nodup :=
    (List.nodup_append.mp hA_split_nodup).1

  -- w1.support and w3.support.tail never meet: positions ≤ idxOf a vs positions > idxOf b.
  have hAC_disjoint : ∀ x, x ∈ w1.support → x ∈ w3.support.tail → False := by
    intro x hx1 hx3
    have hx_le : w.support.idxOf x ≤ w.support.idxOf a := by
      have hx_eq : w.support.idxOf x = w1.support.idxOf x := by
        rw [h_w_split]; exact List.idxOf_append_of_mem hx1
      have hlt' : w1.support.idxOf x < w1.support.length :=
        List.idxOf_lt_length_iff.mpr hx1
      rw [htake_a_len'] at hlt'
      omega
    have hx_notin_Xb : x ∉ (w.takeUntil b hb).support := fun hxXb =>
      hXb_disj_C hxXb hx3
    have hx_gt : w.support.idxOf b < w.support.idxOf x := by
      have hx_eq' : w.support.idxOf x =
          (w.takeUntil b hb).support.length + w3.support.tail.idxOf x := by
        rw [h_b_split]; exact List.idxOf_append_of_notMem hx_notin_Xb
      rw [htake_b_len'] at hx_eq'
      omega
    omega

  refine ⟨w2, ?_, ?_, ?_⟩

  · -- w2.IsPath
    have hedge_support : edge.support = [a, b] := by
      dsimp [edge]
    have hw2_support : w2.support = w1.support ++ b :: w3.support.tail := by
      show (w1.append (edge.append w3)).support =
          w1.support ++ b :: w3.support.tail
      rw [SimpleGraph.Walk.support_append, SimpleGraph.Walk.support_append,
        hedge_support]
      rfl
    have hDisjoint' : ∀ x ∈ w1.support, ∀ y ∈ b :: w3.support.tail, x ≠ y := by
      intro x hx1 y hy rfl
      simp only [List.mem_cons] at hy
      rcases hy with rfl | hy3
      · exact hb_not_w1 hx1
      · exact hAC_disjoint x hx1 hy3

    have hw2_nodup : w2.support.Nodup := by
      rw [hw2_support]
      exact List.nodup_append.mpr
        ⟨hA_nodup, List.nodup_cons.mpr ⟨hb_notin_C, hC_nodup⟩, hDisjoint'⟩
    exact SimpleGraph.Walk.IsPath.mk' hw2_nodup

  · -- support ⊆ s
    intro y hy
    rw [SimpleGraph.Walk.mem_support_append_iff] at hy
    rcases hy with hy1 | hy23
    · have h_mem_append : y ∈ (w1.append (w.dropUntil a ha)).support := by
        rw [SimpleGraph.Walk.mem_support_append_iff]
        exact Or.inl hy1
      have h_eq : (w1.append (w.dropUntil a ha)).support = w.support :=
        congrArg SimpleGraph.Walk.support h_take_spec
      exact hsupp y (h_eq ▸ h_mem_append)
    · rw [SimpleGraph.Walk.mem_support_append_iff] at hy23
      rcases hy23 with hy_edge | hy3
      · simp only [edge, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.mem_cons, List.not_mem_nil, or_false] at hy_edge
        rcases hy_edge with rfl | rfl
        · exact hsupp _ ha
        · exact hsupp _ hb
      · have h_mem_b : y ∈ ((w.takeUntil b hb).append w3).support := by
          rw [SimpleGraph.Walk.mem_support_append_iff]
          exact Or.inr hy3
        have h_eq_b : ((w.takeUntil b hb).append w3).support = w.support :=
          congrArg SimpleGraph.Walk.support h_take_spec_b
        exact hsupp y (h_eq_b ▸ h_mem_b)

  · -- length
    let dropA := w.dropUntil a ha

    have hb_drop : b ∈ dropA.support := by
      by_contra hb_not_drop
      have hb_take : b ∈ (w.takeUntil a ha).support := by
        have hb_w : b ∈ w.support := hb
        rw [← h_take_spec, SimpleGraph.Walk.mem_support_append_iff] at hb_w
        exact hb_w.resolve_right hb_not_drop
      exact hb_not_w1 hb_take

    let mid : G.Walk a b :=
      dropA.takeUntil b hb_drop
    let tailB :=
      dropA.dropUntil b hb_drop

    have h_dropA_split : dropA = mid.append tailB :=
      (dropA.take_spec hb_drop).symm

    have h_mid_ne_zero : mid.length ≠ 0 := by
      intro h0
      have hab_eq : a = b := mid.eq_of_length_eq_zero h0
      have h_idx_eq : w.support.idxOf a = w.support.idxOf b := by rw [hab_eq]
      omega

    have h_mid_ne_one : mid.length ≠ 1 := by
      intro h1
      have h_mid_edge : s(a, b) ∈ mid.edges := by
        cases h_m : mid with
        | nil =>
            have : mid.length = 0 := by rw [h_m]; rfl
            omega
        | cons hadj_step tail =>
            cases h_tail : tail with
            | nil =>
                have h_edges_eq :
                    (SimpleGraph.Walk.cons hadj_step
                      SimpleGraph.Walk.nil).edges = [s(a, b)] := by
                  simp [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
                rw [h_edges_eq]
                exact List.mem_singleton_self _
            | cons hadj2 tail2 =>
                have : 2 ≤ mid.length := by
                  rw [h_m, h_tail]
                  dsimp [SimpleGraph.Walk.length]
                  omega
                omega
      have h_w_edges : mid.edges ⊆ w.edges := by
        intro e he
        have hw_eq : w = w1.append (mid.append tailB) := by
          rw [← h_dropA_split, h_take_spec]
        rw [hw_eq, SimpleGraph.Walk.edges_append, SimpleGraph.Walk.edges_append,
          List.mem_append, List.mem_append]
        exact Or.inr (Or.inl he)
      exact hne_edge (h_w_edges h_mid_edge)

    have h_mid_ge2 : 2 ≤ mid.length := by omega

    have hw_split_len :
        w.length = w1.length + mid.length + tailB.length := by
      have hw_eq : w = w1.append (mid.append tailB) := by
        rw [← h_dropA_split, h_take_spec]
      rw [hw_eq, SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_append]
      omega

    have hmid_idx : mid.length = dropA.support.idxOf b := by
      dsimp [mid]
      rw [SimpleGraph.Walk.length_takeUntil]

    have hab : a ≠ b := by
      intro hab
      subst b
      omega

    have hidx_b :
        w.support.idxOf b =
          w1.support.length + dropA.support.tail.idxOf b := by
      rw [h_w_split]
      exact List.idxOf_append_of_notMem hb_not_w1

    have htail_idx :
        dropA.support.tail.idxOf b = dropA.support.idxOf b - 1 := by
      have hne : dropA.support ≠ [] := by simp [dropA]
      have hhead : dropA.support.head hne ≠ b := by
        rw [SimpleGraph.Walk.head_support]
        exact hab
      exact List.idxOf_tail_of_head_ne hne hhead

    have htake_b_ge :
        w1.length + 2 ≤ (w.takeUntil b hb).length := by
      rw [htake_a_len, htake_b_len]
      rw [hidx_b, htail_idx, hmid_idx.symm]
      rw [SimpleGraph.Walk.length_support]
      omega

    dsimp only [w2]
    rw [SimpleGraph.Walk.length_append]
    show w1.length + (edge.append w3).length < w.length
    rw [SimpleGraph.Walk.length_append]

    have hedge_len : edge.length = 1 := by dsimp [edge]
    rw [hedge_len]

    have hw_len_b :
        w.length = (w.takeUntil b hb).length + w3.length := by
      rw [← SimpleGraph.Walk.length_append, h_take_spec_b]
    rw [hw_len_b]
    omega


-- The main induction, repeatedly applying the helper until no chord remains:
set_option linter.unusedSectionVars false in
theorem exists_chordless_path {s : Set V} {p q : V}
    (w : G.Walk p q) (hpath : w.IsPath)
    (hsupp : ∀ x ∈ w.support, x ∈ s) :
    ∃ w' : G.Walk p q, w'.IsPath ∧ (∀ x ∈ w'.support, x ∈ s) ∧
      w'.length ≤ w.length ∧
      ∀ a ∈ w'.support, ∀ b ∈ w'.support,
        a ≠ b → G.Adj a b → s(a, b) ∈ w'.edges := by
  classical

  suffices H :
      ∀ n, ∀ (w : G.Walk p q), w.IsPath →
        (∀ x ∈ w.support, x ∈ s) →
        w.length < n →
        ∃ w' : G.Walk p q, w'.IsPath ∧
          (∀ x ∈ w'.support, x ∈ s) ∧
          w'.length ≤ w.length ∧
          ∀ a ∈ w'.support, ∀ b ∈ w'.support,
            a ≠ b → G.Adj a b → s(a, b) ∈ w'.edges from
    H (w.length + 1) w hpath hsupp (Nat.lt_succ_self w.length)

  intro n
  induction' n using Nat.strong_induction_on with n ih
  intro w hpath hsupp hwlen

  by_cases hchord :
      ∃ a ∈ w.support, ∃ b ∈ w.support,
        a ≠ b ∧ G.Adj a b ∧ s(a, b) ∉ w.edges

  · obtain ⟨a, ha, b, hb, hab, hadj, hne_edge⟩ := hchord

    have hidx_ne :
        w.support.idxOf a ≠ w.support.idxOf b := by
      intro heq

      have h_get_a :
          w.support[w.support.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) = a :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr ha)

      have h_get_b :
          w.support[w.support.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) = b :=
        List.getElem_idxOf (List.idxOf_lt_length_iff.mpr hb)

      have h_same :
          w.support[w.support.idxOf a]'(List.idxOf_lt_length_iff.mpr ha) =
          w.support[w.support.idxOf b]'(List.idxOf_lt_length_iff.mpr hb) := by
        congr 1

      exact hab (h_get_a.symm.trans (h_same.trans h_get_b))

    by_cases hlt : w.support.idxOf a < w.support.idxOf b

    · have hcs :=
        chord_gives_shortcut G w hpath hsupp
          a b ha hb hlt hadj hne_edge
      set w2 := hcs.choose with hw2_def
      have hw2p : w2.IsPath := hcs.choose_spec.1
      have hw2s : ∀ x ∈ w2.support, x ∈ s := hcs.choose_spec.2.1
      have hw2lt : w2.length < w.length := hcs.choose_spec.2.2

      have hm : w2.length + 1 < n := by
        exact lt_of_le_of_lt (Nat.succ_le_of_lt hw2lt) hwlen

      have hrec :
          ∃ w' : G.Walk p q, w'.IsPath ∧
            (∀ x ∈ w'.support, x ∈ s) ∧
            w'.length ≤ w2.length ∧
            ∀ a ∈ w'.support, ∀ b ∈ w'.support,
              a ≠ b → G.Adj a b → s(a, b) ∈ w'.edges :=
        ih (w2.length + 1) hm w2 hw2p hw2s
          (Nat.lt_succ_self w2.length)

      rcases hrec with ⟨w', hw'p, hw's, hw'len, hw'c⟩
      exact ⟨w', hw'p, hw's, hw'len.trans hw2lt.le, hw'c⟩

    · have hgt : w.support.idxOf b < w.support.idxOf a := by
        omega

      have hcs :=
        chord_gives_shortcut G w hpath hsupp
          b a hb ha hgt hadj.symm
          (by rwa [Sym2.eq_swap] at hne_edge)
      set w2 := hcs.choose with hw2_def
      have hw2p : w2.IsPath := hcs.choose_spec.1
      have hw2s : ∀ x ∈ w2.support, x ∈ s := hcs.choose_spec.2.1
      have hw2lt : w2.length < w.length := hcs.choose_spec.2.2

      have hm : w2.length + 1 < n := by
        exact lt_of_le_of_lt (Nat.succ_le_of_lt hw2lt) hwlen

      have hrec :
          ∃ w' : G.Walk p q, w'.IsPath ∧
            (∀ x ∈ w'.support, x ∈ s) ∧
            w'.length ≤ w2.length ∧
            ∀ a ∈ w'.support, ∀ b ∈ w'.support,
              a ≠ b → G.Adj a b → s(a, b) ∈ w'.edges :=
        ih (w2.length + 1) hm w2 hw2p hw2s
          (Nat.lt_succ_self w2.length)

      rcases hrec with ⟨w', hw'p, hw's, hw'len, hw'c⟩
      exact ⟨w', hw'p, hw's, hw'len.trans hw2lt.le, hw'c⟩

  · push Not at hchord
    exact ⟨w, hpath, hsupp, le_rfl, hchord⟩
end DavidNohejl.Erdos.EP64
