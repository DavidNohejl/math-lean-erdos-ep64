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

end DavidNohejl.Erdos.EP64
