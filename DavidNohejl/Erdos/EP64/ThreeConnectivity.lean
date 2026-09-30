import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic
import DavidNohejl.Erdos.EP64.Gadget
import DavidNohejl.Erdos.EP64.Walks
import DavidNohejl.Erdos.EP64.ChordResolution
import Mathlib.Tactic
import Mathlib.Combinatorics.SimpleGraph.Finite

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

universe u
variable {V : Type u} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]

open scoped Classical

-- set_option diagnostics true

-- =====================================================================
-- MASTER GADGET AVOIDANCE AND IMPOSSIBILITY
-- =====================================================================


/-- Degree and `Fintype.card` of a neighbor set agree for an explicit `Fintype` instance. -/
lemma card_neighborSet_eq_degree_explicit {W : Type*} (H : _root_.SimpleGraph W) (v : W)
    (inst : Fintype (H.neighborSet v)) :
    @Fintype.card (H.neighborSet v) inst = @SimpleGraph.degree W H v inst := by
  let := inst
  exact _root_.SimpleGraph.card_neighborSet_eq_degree H v


set_option linter.unusedSectionVars false in
lemma minimal_counterexample_connected [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G) :
    G.Connected := by
  classical

  refine ⟨?_⟩
  intro u v
  by_contra h_not_reach

  let s : Set V := {w : V | G.Reachable u w}

  have hu_in_s : u ∈ s := SimpleGraph.Reachable.refl u

  have hv_notin_s : v ∉ s := by
    intro hv
    exact h_not_reach hv

  have h_proper : s ≠ Set.univ := by
    intro h_univ
    have : v ∈ s := by
      rw [h_univ]
      exact Set.mem_univ v
    exact hv_notin_s this

  obtain ⟨⟨x, hx⟩, hx_deg⟩ :=
    minimal_ce_proper_induced_low_degree G h_min s h_proper

  have h_all_in_s : ∀ w : V, G.Adj x w → w ∈ s := by
    intro w hw
    exact hx.trans hw.reachable

  have h_deg_eq :
      (G.induce s).degree ⟨x, hx⟩ = G.degree x := by
    rw [← SimpleGraph.card_neighborSet_eq_degree,
        ← SimpleGraph.card_neighborSet_eq_degree]

    apply Fintype.card_congr

    refine
      { toFun := fun w => ⟨w.1.1, w.2⟩
        invFun := fun w =>
          ⟨⟨w.1, h_all_in_s w.1 w.2⟩, w.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl }

  have hx_deg_G : G.degree x ≤ 2 := by
    rw [← h_deg_eq]
    exact hx_deg

  have h3 : G.degree x = 3 := by
    convert h_min.2 x

  omega


/-- In Branch 2, an interior chord of w_mid gives a chord of C_nu in G'.
    Resolving it via `chord_resolution_with_ep64` yields a shorter cycle avoiding
    the synthetic edge, which lifts to a dyadic cycle in G, contradicting `h_min`. -/
lemma branch2_interior_chord_impossible
    {V : Type u} [Fintype V] [DecidableEq V] {G : SimpleGraph V} [∀ v, Fintype (G.neighborSet v)]
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    (u_p u_q : V) (hu_p_notin : u_p ∉ E.s) (hu_q_notin : u_q ∉ E.s) (h_ne : u_p ≠ u_q)
    (h_no_chord : ¬ G.Adj u_p u_q)
    (k : ℕ) (hk_ge1 : 1 ≤ k)
    (C_nu : (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).Walk ⟨u_p, hu_p_notin⟩ ⟨u_p, hu_p_notin⟩)
    (hC_nu_cycle : C_nu.IsCycle)
    (hC_nu_len : C_nu.length = 2 ^ k)
    (h_edge_in_nu : s((⟨u_p, hu_p_notin⟩ : E.RemainderPQ), (⟨u_q, hu_q_notin⟩ : E.RemainderPQ)) ∈ C_nu.edges)
    (w_rem : (E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne).Walk ⟨u_p, hu_p_notin⟩ ⟨u_q, hu_q_notin⟩)
    (hw_rem_no_synth : s((⟨u_p, hu_p_notin⟩ : E.RemainderPQ), (⟨u_q, hu_q_notin⟩ : E.RemainderPQ)) ∉ w_rem.edges)
    (hw_rem_edges_sub : ∀ e ∈ w_rem.edges, e ∈ C_nu.edges)
    (hw_rem_complete : ∀ e ∈ C_nu.edges,
    e = s((⟨u_p, hu_p_notin⟩ : E.RemainderPQ), (⟨u_q, hu_q_notin⟩ : E.RemainderPQ)) ∨ e ∈ w_rem.edges)
    (hw_rem_supp_sub : ∀ v ∈ w_rem.support, v ∈ C_nu.support)
    (a_rem b_rem : E.RemainderPQ)
    (ha_rem : a_rem ∈ w_rem.support) (hb_rem : b_rem ∈ w_rem.support)
    (hab_rem : a_rem ≠ b_rem)
    (hadj_G : G.Adj (a_rem : V) (b_rem : V))
    (hne_edge_rem : s(a_rem, b_rem) ∉ w_rem.edges) :
    False := by
  classical
  let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
  let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩
  have h_up_val : (node_up : V) = u_p := rfl
  have h_uq_val : (node_uq : V) = u_q := rfl
  let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne
  have hadj_G' : G'.Adj a_rem b_rem := Or.inl hadj_G
  have ha_nu : a_rem ∈ C_nu.support := hw_rem_supp_sub a_rem ha_rem
  have hb_nu : b_rem ∈ C_nu.support := hw_rem_supp_sub b_rem hb_rem

  have h_chord_not_Cnu : s(a_rem, b_rem) ∉ C_nu.edges := by
    intro h_in_Cnu
    by_cases h_synth : s(a_rem, b_rem) = s(node_up, node_uq)
    · rw [Sym2.eq_iff] at h_synth
      rcases h_synth with ⟨h1, h2⟩ | ⟨h1, h2⟩
      · have ha_eq : (a_rem : V) = u_p := (congrArg Subtype.val h1).trans h_up_val
        have hb_eq : (b_rem : V) = u_q := (congrArg Subtype.val h2).trans h_uq_val
        have h_adj : G.Adj u_p u_q := by
          rw [← ha_eq, ← hb_eq]
          exact hadj_G
        exact h_no_chord h_adj
      · have ha_eq : (a_rem : V) = u_q := (congrArg Subtype.val h1).trans h_uq_val
        have hb_eq : (b_rem : V) = u_p := (congrArg Subtype.val h2).trans h_up_val
        have h_adj : G.Adj u_p u_q := by
          rw [← hb_eq, ← ha_eq]
          exact hadj_G.symm
        exact h_no_chord h_adj
    · exfalso
      have h_cases : s(a_rem, b_rem) ∈ w_rem.edges ∨ s(a_rem, b_rem) = s(node_up, node_uq) := by
        rcases hw_rem_complete (s(a_rem, b_rem)) h_in_Cnu with h_eq | h_mem
        · exact Or.inr h_eq
        · exact Or.inl h_mem
      rcases h_cases with h_rem_mem | heq
      · exact hne_edge_rem h_rem_mem
      · exact h_synth heq

  have hadj_synth : G'.Adj node_up node_uq := by
    dsimp [G', TwoAttachmentGadget.reducedGraphPQ]
    right; left
    exact ⟨rfl, rfl⟩

  obtain ⟨L₂, hL₂_ge, hL₂_lt, C₂, hC₂_cycle, hC₂_len⟩ :=
    chord_resolution_with_ep64 G' node_up node_uq
      hadj_synth C_nu hC_nu_cycle k hC_nu_len h_edge_in_nu
      a_rem b_rem ha_nu hb_nu hab_rem hadj_G' h_chord_not_Cnu

  have h_edges_in_G : ∀ ⦃x y : E.RemainderPQ⦄, s(x, y) ∈ C₂.edges → G.Adj (x : V) (y : V) := by
    intro x y hxy
    have hadj_del := C₂.adj_of_mem_edges hxy
    obtain ⟨hadj_G'_xy, h_not_synth⟩ := hadj_del
    have hne_xy : x ≠ y := G'.ne_of_adj hadj_G'_xy
    dsimp [G', TwoAttachmentGadget.reducedGraphPQ] at hadj_G'_xy
    rcases hadj_G'_xy with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h_orig
    · exfalso
      apply h_not_synth
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hne_xy⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      left
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exfalso
      apply h_not_synth
      rw [SimpleGraph.fromEdgeSet_adj]
      refine ⟨?_, hne_xy⟩
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      right
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩

  have h_valid : ∀ d ∈ C₂.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
    intro d hd
    have hd_edge : d.edge ∈ C₂.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    exact h_edges_in_G hd_edge

  let C₂_G := walk_lift_to_G Subtype.val C₂ h_valid
  have hC₂_G_cycle : C₂_G.IsCycle :=
    walk_lift_to_G_isCycle Subtype.val C₂ (fun _ _ _ _ h => Subtype.val_injective h) h_valid hC₂_cycle
  have hC₂_G_len : C₂_G.length = L₂ := by
    rw [walk_lift_to_G_length Subtype.val C₂ h_valid, hC₂_len]

  have h_dyadic : L₂ ∈ cycle_lengths G := ⟨(a_rem : V), C₂_G, hC₂_G_cycle, hC₂_G_len⟩
  have h_power : IsPowerOfTwo L₂ := by
    sorry -- this is HARD so_rry, unclear how to proceed
  exact h_min.1.2.1 L₂ h_dyadic h_power

set_option linter.unusedSectionVars false in
/-- When `extP = 1` and `extQ = 1`, there exists an external path of length `2^k` (if u_p = u_q)
    or `2^k + 1` (if u_p ≠ u_q) avoiding the interior of the gadget. -/
theorem TwoAttachmentGadget.exists_external_path_of_forced_cycle_ext1_ext1
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (h_extP : E.extP G = 1)
    (h_extQ : E.extQ G = 1)
    (_h_nonempty_interior : (E.s \ {E.p, E.q}).Nonempty) :
    ∃ (shift : ℕ), (∃ k : ℕ, 1 ≤ k ∧ (shift = 2 ^ k ∨ shift = 2 ^ k + 1)) ∧
      ∃ (w : G.Walk E.p E.q), w.IsPath ∧
        (∀ x ∈ w.support, x ∉ E.s \ {E.p, E.q}) ∧
        (∀ a ∈ w.support, ∀ b ∈ w.support,
          a ∉ ({E.p, E.q} : Set V) → b ∉ ({E.p, E.q} : Set V) →
          a ≠ b → G.Adj a b → s(a, b) ∈ w.edges) ∧
        w.length = shift := by
  classical
  obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ := E.exists_unique_ext_neighbor_p G h_extP
  obtain ⟨u_q, hu_q_adj, hu_q_notin, hu_q_uniq⟩ := E.exists_unique_ext_neighbor_q G h_extQ
  by_cases h_eq : u_p = u_q
  · -- Branch 0: u_p = u_q. The walk p - u_p - q has length 2 = 2^1.
    subst h_eq
    let w_step2 : G.Walk u_p E.q := SimpleGraph.Walk.cons hu_q_adj.symm SimpleGraph.Walk.nil
    let w : G.Walk E.p E.q := SimpleGraph.Walk.cons hu_p_adj w_step2
    refine ⟨2, ⟨1, le_rfl, Or.inl rfl⟩, w, ?_, ?_, ?_, rfl⟩
    · -- w is a Path
      have hp_ne_up : E.p ≠ u_p := fun h => hu_p_notin (h ▸ E.hp_mem)
      have hup_ne_q : u_p ≠ E.q := fun h => hu_p_notin (h ▸ E.hq_mem)
      refine ⟨⟨?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
        rw [List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        rw [List.mem_singleton]
        intro h_symm
        rw [Sym2.eq_iff] at h_symm
        rcases h_symm with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hp_ne_up h1
        · exact E.h_ne h1
      · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil]
        rw [List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · intro h
          rcases List.mem_cons.mp h with rfl | h_mem
          · exact hp_ne_up rfl
          · exact E.h_ne (List.mem_singleton.mp h_mem)
        · intro h
          exact hup_ne_q (List.mem_singleton.mp h)
    · -- support avoids s \ {p, q}
      intro x hx h_diff
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil] at hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact h_diff.2 (Or.inl rfl)
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hu_p_notin h_diff.1
        · rw [List.mem_singleton] at hx2
          subst hx2
          exact h_diff.2 (Or.inr rfl)
    · -- Branch 0 chordlessness: only one interior vertex u_p
      intro a ha b hb ha_pq hb_pq hab _hadj
      exfalso
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons,
          SimpleGraph.Walk.support_nil] at ha hb
      have ha_eq : a = u_p := by
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact absurd (Or.inl rfl) ha_pq
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · rfl
          · rw [List.mem_singleton] at ha2
            exact absurd (Or.inr ha2) ha_pq
      have hb_eq : b = u_p := by
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact absurd (Or.inl rfl) hb_pq
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · rfl
          · rw [List.mem_singleton] at hb2
            exact absurd (Or.inr hb2) hb_pq
      exact hab (ha_eq.trans hb_eq.symm)

  · -- u_p ≠ u_q
    have h_ne : u_p ≠ u_q := h_eq
    by_cases h_chord : G.Adj u_p u_q
    · -- Branch 1: Chordal bypass. p - u_p - u_q - q has length 3 = 2^1 + 1.
      let w_mid : G.Walk u_p u_q := SimpleGraph.Walk.cons h_chord SimpleGraph.Walk.nil
      have hw_mid_path : w_mid.IsPath := by
        refine ⟨⟨?_⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]
          exact List.nodup_singleton _
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons]
          refine ⟨fun h => ?_, List.nodup_singleton _⟩
          rw [List.mem_singleton] at h
          exact h_chord.ne h
      have hw_mid_supp : ∀ x ∈ w_mid.support, x ∉ E.s := by
        intro x hx
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
        rcases List.mem_cons.mp hx with rfl | h_sing
        · exact hu_p_notin
        · rw [List.mem_singleton] at h_sing
          subst h_sing
          exact hu_q_notin
      have hw_mid_chordless : ∀ a ∈ w_mid.support, ∀ b ∈ w_mid.support,
          a ≠ b → G.Adj a b → s(a, b) ∈ w_mid.edges := by
        intro a ha b hb hab _hadj
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
          List.mem_singleton] at ha hb
        rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · rw [Sym2.eq_swap]
        · exact absurd rfl hab

      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len, hw_mid_chordless⟩ :=
        TwoAttachmentGadget.path_sandwich_ends G E hu_p_adj hu_q_adj w_mid hw_mid_path hw_mid_supp hw_mid_chordless

      refine ⟨3, ⟨1, le_rfl, Or.inr rfl⟩, w_full, hw_full_path, hw_full_supp, ?_, ?_⟩
      · -- Branch 1 chordlessness
        sorry
      · rw [hw_full_len]
        have : w_mid.length = 1 := rfl
        omega

    · -- Branch 2: Double-suppressed graph reduction
      have h_no_chord : ¬ G.Adj u_p u_q := h_chord
      let G' :=  E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne

      have h_min_deg : ∀ v : E.RemainderPQ, 3 ≤ G'.degree v :=
        TwoAttachmentGadget.reducedGraphPQ_min_deg G E h_min.1 hu_p_adj hu_p_notin hu_p_uniq
          hu_q_adj hu_q_notin hu_q_uniq h_ne h_no_chord

      have h_card_lt : Fintype.card E.RemainderPQ < Fintype.card V :=
        TwoAttachmentGadget.remainderPQ_card_lt G E

      have h_not_avoids : ¬ AvoidsDyadic (cycle_lengths G') :=
        h_min.left.right.right E.RemainderPQ G' h_card_lt h_min_deg

      rw [AvoidsDyadic] at h_not_avoids
      push Not at h_not_avoids
      obtain ⟨ℓ, h_mem, k, rfl⟩ := h_not_avoids
      rcases h_mem with ⟨v_start, C, hC_cycle, hC_len_eq⟩

      have hk_ge1 : 1 ≤ k := by
        by_contra! h_zero
        have : k = 0 := by omega
        subst this
        have h_len_one : C.length = 1 := by simpa using hC_len_eq
        cases C with
        | nil =>
          dsimp [SimpleGraph.Walk.length] at h_len_one
          omega
        | cons h_adj w' =>
          cases w' with
          | nil => exact G'.loopless.irrefl v_start h_adj
          | cons h_adj2 w'' =>
            dsimp [SimpleGraph.Walk.length] at h_len_one
            omega

      let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
      let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩

      have h_contains_edge : s(node_up, node_uq) ∈ C.edges := by
        by_contra h_not_mem
        have h_edges_in_G : ∀ ⦃x y : E.RemainderPQ⦄, s(x, y) ∈ C.edges → G.Adj (x : V) (y : V) := by
          intro x y hxy
          have hadj := C.adj_of_mem_edges hxy
          dsimp [G', TwoAttachmentGadget.reducedGraphPQ] at hadj
          rcases hadj with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h_orig
          · exfalso; apply h_not_mem
            have : s(x, y) = s(node_up, node_uq) := by
              rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
            rwa [this] at hxy
          · exfalso; apply h_not_mem
            have : s(x, y) = s(node_up, node_uq) := by
              rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
            rwa [this] at hxy

        have h_cycle_in_G : ∃ (u : V) (C_G : G.Walk u u), C_G.IsCycle ∧ C_G.length = 2 ^ k := by
          have h_valid : ∀ d ∈ C.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
            intro d hd
            have hd_edge : d.edge ∈ C.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
            exact h_edges_in_G hd_edge
          let C_G := walk_lift_to_G Subtype.val C h_valid
          refine ⟨(v_start : V), C_G, ?_, ?_⟩
          · exact walk_lift_to_G_isCycle Subtype.val C (fun _ _ _ _ h => Subtype.val_injective h) h_valid hC_cycle
          · rw [walk_lift_to_G_length Subtype.val C h_valid, hC_len_eq]

        obtain ⟨u, C_G, hCG_cycle, hCG_len⟩ := h_cycle_in_G
        have h_dyadic : 2 ^ k ∈ cycle_lengths G := ⟨u, C_G, hCG_cycle, hCG_len⟩
        exact h_min.left.right.left (2 ^ k) h_dyadic ⟨k, rfl⟩

      have h_nodeUp_mem_supp : node_up ∈ C.support :=
        SimpleGraph.Walk.fst_mem_support_of_mem_edges C h_contains_edge

      let C_nu : G'.Walk node_up node_up := C.rotate node_up h_nodeUp_mem_supp

      have hC_nu_cycle : C_nu.IsCycle := hC_cycle.rotate h_nodeUp_mem_supp

      have hC_nu_len : C_nu.length = 2 ^ k := by
        have h_rot_len : C_nu.length = C.length := by
          dsimp [C_nu, SimpleGraph.Walk.rotate]
          rw [SimpleGraph.Walk.length_append, add_comm]
          have h_take := SimpleGraph.Walk.take_spec C h_nodeUp_mem_supp
          have h_len := congrArg SimpleGraph.Walk.length h_take
          rw [SimpleGraph.Walk.length_append] at h_len
          exact h_len
        rw [h_rot_len, hC_len_eq]

      have h_edge_in_nu : s(node_up, node_uq) ∈ C_nu.edges := by
        dsimp [C_nu, SimpleGraph.Walk.rotate]
        rw [SimpleGraph.Walk.edges_append, List.mem_append, or_comm]
        have h_take := SimpleGraph.Walk.take_spec C h_nodeUp_mem_supp
        have h_edges := congrArg SimpleGraph.Walk.edges h_take.symm
        rw [SimpleGraph.Walk.edges_append] at h_edges
        rw [h_edges] at h_contains_edge
        exact List.mem_append.mp h_contains_edge

      have h_node_ne : node_up ≠ node_uq := fun h => h_ne (congrArg Subtype.val h)
      obtain ⟨w_rem, hw_rem_path, hw_rem_len, hw_rem_no_synth,
        hw_rem_complete, hw_rem_edges_sub, hw_rem_supp_sub⟩ :=
      cycle_split_at_edge_generic G' h_node_ne k hk_ge1 C_nu hC_nu_cycle hC_nu_len h_edge_in_nu

      have h_valid : ∀ d ∈ w_rem.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
        intro d hd
        have hd_edge : d.edge ∈ w_rem.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
        have hadj := w_rem.adj_of_mem_edges hd_edge
        dsimp [G', TwoAttachmentGadget.reducedGraphPQ] at hadj
        rcases hadj with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h_orig
        · exfalso; apply hw_rem_no_synth
          have : d.edge = s(node_up, node_uq) := by
            show s(d.toProd.1, d.toProd.2) = s(node_up, node_uq)
            rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
          rwa [this] at hd_edge
        · exfalso; apply hw_rem_no_synth
          have : d.edge = s(node_up, node_uq) := by
            show s(d.toProd.1, d.toProd.2) = s(node_up, node_uq)
            rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
          rwa [this] at hd_edge

      let w_mid : G.Walk u_p u_q := walk_lift_to_G Subtype.val w_rem h_valid

      have hw_mid_len : w_mid.length = 2 ^ k - 1 :=
        (walk_lift_to_G_length Subtype.val w_rem h_valid).trans hw_rem_len

      have hw_mid_path : w_mid.IsPath := by
        have h_edges : w_mid.edges = w_rem.edges.map (Sym2.map Subtype.val) :=
          walk_lift_to_G_edges Subtype.val w_rem h_valid
        have h_sup : w_mid.support = w_rem.support.map Subtype.val :=
          walk_lift_to_G_support Subtype.val w_rem h_valid
        have h_mapped_edges_nodup : (w_rem.edges.map (Sym2.map Subtype.val)).Nodup :=
          List.Nodup.map (Sym2.map.injective Subtype.val_injective) hw_rem_path.edges_nodup
        have h_mapped_nodup : (w_rem.support.map Subtype.val).Nodup :=
          List.Nodup.map Subtype.val_injective hw_rem_path.support_nodup
        have h_w_edges_nodup : w_mid.edges.Nodup :=
          (congrArg List.Nodup h_edges).mpr h_mapped_edges_nodup
        have h_w_nodup : w_mid.support.Nodup :=
          (congrArg List.Nodup h_sup).mpr h_mapped_nodup
        exact ⟨⟨h_w_edges_nodup⟩, h_w_nodup⟩

      have hw_mid_supp : ∀ x ∈ w_mid.support, x ∉ E.s := by
        intro x hx
        have h_sup : w_mid.support = w_rem.support.map Subtype.val :=
          walk_lift_to_G_support Subtype.val w_rem h_valid
        rw [h_sup] at hx
        obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
        exact y.property

      have hw_mid_chordless : ∀ a ∈ w_mid.support, ∀ b ∈ w_mid.support,
          a ≠ b → G.Adj a b → s(a, b) ∈ w_mid.edges := by
        intro a ha b hb hab hadj
        by_contra hne_edge
        have h_sup : w_mid.support = w_rem.support.map Subtype.val :=
          walk_lift_to_G_support Subtype.val w_rem h_valid
        have h_edges : w_mid.edges = w_rem.edges.map (Sym2.map Subtype.val) :=
          walk_lift_to_G_edges Subtype.val w_rem h_valid
        rw [h_sup] at ha hb
        obtain ⟨a_rem, ha_rem, rfl⟩ := List.mem_map.mp ha
        obtain ⟨b_rem, hb_rem, rfl⟩ := List.mem_map.mp hb

        have hab_rem : a_rem ≠ b_rem := by
          intro h
          apply hab
          exact congrArg Subtype.val h

        have hadj_G : G.Adj (a_rem : V) (b_rem : V) := hadj

        have hne_edge_rem : s(a_rem, b_rem) ∉ w_rem.edges := by
          intro h_mem
          apply hne_edge
          rw [h_edges, List.mem_map]
          exact ⟨s(a_rem, b_rem), h_mem, rfl⟩

        exact branch2_interior_chord_impossible h_min E u_p u_q hu_p_notin hu_q_notin h_ne
          h_no_chord k hk_ge1 C_nu hC_nu_cycle hC_nu_len h_edge_in_nu w_rem hw_rem_no_synth
          hw_rem_edges_sub hw_rem_complete hw_rem_supp_sub a_rem b_rem ha_rem hb_rem hab_rem hadj_G hne_edge_rem

      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len, hw_full_chordless⟩ :=
        E.path_sandwich_ends G hu_p_adj hu_q_adj
          w_mid hw_mid_path hw_mid_supp hw_mid_chordless

      refine ⟨
        2 ^ k + 1,
        ⟨k, hk_ge1, Or.inr rfl⟩,
        w_full,
        hw_full_path,
        hw_full_supp,
        hw_full_chordless,
        ?_
      ⟩
      · rw [hw_full_len, hw_mid_len]
        have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega

/-- In the `ext(p) = 1, ext(q) = 1` regime, the forced external path yields
    either a shift of `2^k` (if u_p = u_q, length 2) or `2^k + 1` (if u_p ≠ u_q). -/
theorem TwoAttachmentGadget.spliced_length_avoids_dyadic_ext1_ext1
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (h_extP : E.extP G = 1)
    (h_extQ : E.extQ G = 1)
    (h_nonempty_interior : (E.s \ {E.p, E.q}).Nonempty) :
    ∃ (shift : ℕ), (∃ k : ℕ, shift = 2 ^ k ∨ shift = 2 ^ k + 1) ∧
      ∀ ℓ ∈ PathLengths G E.toSubgraph E.p E.q,
        ¬ IsPowerOfTwo (ℓ + shift) := by
  obtain ⟨shift, ⟨k, hk, hshift⟩, w_ext, hw_ext_path, hw_ext_supp, _hw_ext_chordless, hw_ext_len⟩ :=
    E.exists_external_path_of_forced_cycle_ext1_ext1
      G h_min h_extP h_extQ h_nonempty_interior

  refine ⟨shift, ⟨k, hshift⟩, ?_⟩
  intro ℓ h_ell

  obtain ⟨w_int, hw_int_path, hw_int_supp, hw_int_len⟩ := h_ell

  have h_disjoint : ∀ x ∈ w_ext.support, x ∈ w_int.support → x = E.p ∨ x = E.q := by
    intro x hx_ext hx_int
    have h_in_s : x ∈ E.s := hw_int_supp x hx_int
    have h_notin_diff := hw_ext_supp x hx_ext
    by_contra h_not_pq
    exact h_notin_diff ⟨h_in_s, h_not_pq⟩

  let C := w_int.append w_ext.reverse

  have hC_len : C.length = ℓ + shift := by
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse]
    rw [hw_int_len, hw_ext_len]

  have h_cycle_len : 3 ≤ w_int.length + w_ext.length := by
    have h_int_pos : 1 ≤ w_int.length := by
      by_contra h_zero
      have : w_int.length = 0 := by omega
      have : E.p = E.q := SimpleGraph.Walk.eq_of_length_eq_zero this
      exact E.h_ne this
    have h_ext_ge_2 : 2 ≤ w_ext.length := by
      rw [hw_ext_len]
      rcases hshift with rfl | rfl
      · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
        omega
      · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        omega
    omega

  have h_disj' : ∀ x, x ∈ w_int.support → x ∈ w_ext.support → x = E.p ∨ x = E.q :=
    fun x hx_int hx_ext => h_disjoint x hx_ext hx_int

  have hC_cycle : C.IsCycle := by
    refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path hw_ext_path.reverse ?_ ?_
    · intro x hx_int hx_ext_rev
      have hx_int_supp : x ∈ w_int.support := List.mem_of_mem_tail hx_int
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev
      have hx_ext_in_rev : x ∈ w_ext.support.reverse := List.mem_of_mem_tail hx_ext_rev
      have hx_ext_supp : x ∈ w_ext.support := by rwa [List.mem_reverse] at hx_ext_in_rev
      rcases h_disjoint x hx_ext_supp hx_int_supp with rfl | rfl
      · -- Case x = E.p: p cannot be in the tail of w_int
        have h_nodup := hw_int_path.support_nodup
        rw [w_int.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_int
      · -- Case x = E.q: q cannot be in the tail of w_ext.reverse
        have h_rev_path : w_ext.reverse.IsPath := hw_ext_path.reverse
        have h_nodup := h_rev_path.support_nodup
        rw [w_ext.reverse.support_eq_cons] at h_nodup
        rw [← SimpleGraph.Walk.support_reverse] at hx_ext_rev
        exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
    · -- Case refine_2: Prove 1 < w_int.length ∨ 1 < w_ext.reverse.length
      rw [SimpleGraph.Walk.length_reverse]
      omega

  have h_avoid_cycle := h_min.1.2.1  -- or h_min.1.h_no_dyadic
  have h_no_dyadic : ¬ IsPowerOfTwo C.length := h_avoid_cycle C.length ⟨E.p, C, hC_cycle, rfl⟩
  rwa [hC_len] at h_no_dyadic


/-- Given a component C and a 2-cut {p, q} where p has exactly 1 neighbor w in C
    and q has 2 neighbors in C, shifting the cut to {w, q} on C ∪ {q} yields
    a valid TwoAttachmentGadget. -/
lemma cut_shift_gadget [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)]
    (p q : V) (hp_S : p ∈ S) (hq_S : q ∈ S) (hpq_ne : p ≠ q)
    (hS_eq : S = {p, q}) (hnadj_pq : ¬ G.Adj p q)
    (C : Set V) [Fintype C]
    (hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S)
    (h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S)
    (s : Set V) (hs_eq : s = C ∪ S) [Fintype s]
    [∀ v : s, Fintype ((G.induce s).neighborSet v)]
    (hp_mem : p ∈ s) (hq_mem : q ∈ s)
    (hp_one : (G.induce s).degree ⟨p, hp_mem⟩ = 1)
    (hq_two : (G.induce s).degree ⟨q, hq_mem⟩ = 2)
    (h_size : 2 * Fintype.card ↥s ≤ Fintype.card V +2) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by

  have h_cubic : ∀ v : V, G.degree v = 3 := by
    intro v
    convert h_min.right v

  have hp_one_fin : ((G.induce s).neighborFinset ⟨p, hp_mem⟩).card = 1 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hp_one]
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

  have h_deg_rest' : ∀ v : s', (v : V) ≠ w → (v : V) ≠ q → (G.induce s').degree v = 3 := by
    intro ⟨v, hv_s'⟩ hv_ne_w hv_ne_q
    have hv_C : v ∈ C := by
      have hv_or : v ∈ C ∨ v ∈ ({q} : Set V) := hv_s'
      rcases hv_or with hv_C | hv_q
      · exact hv_C
      · rw [Set.mem_singleton_iff] at hv_q
        exact False.elim (hv_ne_q hv_q)
    have h_all : ∀ z, G.Adj v z → z ∈ s' := h_sealed' v hv_s' hv_ne_w hv_ne_q
    have h_eq : (G.induce s').degree ⟨v, hv_s'⟩ = G.degree v := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      apply Fintype.card_congr
      exact {
        toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun a => ⟨⟨a.1, h_all a.1 a.2⟩, a.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
      }
    rw [h_eq, h_cubic v]

  have h_deg_w' : (G.induce s').degree ⟨w, hw_s'⟩ = 2 := by
    classical
    have h_p_not : p ∉ s' := by
      intro h
      have hp_or : p ∈ C ∨ p ∈ ({q} : Set V) := h
      rcases hp_or with hp_C | hp_q
      · exact (hC_sub hp_C) hp_S
      · rw [Set.mem_singleton_iff] at hp_q
        exact hpq_ne hp_q
    have e_split :
        {a : G.neighborSet w // (a : V) = p} ⊕
        {a : G.neighborSet w // (a : V) ≠ p} ≃ G.neighborSet w :=
      Equiv.sumCompl (fun (a : G.neighborSet w) => (a : V) = p)
    have h_left : Fintype.card {a : G.neighborSet w // (a : V) = p} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨⟨p, hpw_adj.symm⟩, rfl⟩, ?_⟩
      rintro ⟨⟨a, ha⟩, ha_eq⟩
      ext
      exact ha_eq
    have e_right : {a : G.neighborSet w // (a : V) ≠ p} ≃ (G.induce s').neighborSet ⟨w, hw_s'⟩ := {
      toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
        ⟨⟨a, by
          by_cases ha_C : a ∈ C
          · exact Set.mem_union_left {q} ha_C
          · have ha_S := h_sealed_C w hw_C a ha_adj ha_C
            have ha_pq : a = p ∨ a = q := by
              have h := ha_S
              rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases ha_pq with hap | haq
            · exact False.elim (ha_ne hap)
            · exact Set.mem_union_right C (haq ▸ Set.mem_singleton q)⟩, ha_adj⟩
      invFun := fun ⟨⟨a, ha_s_mem'⟩, ha_adj⟩ =>
        ⟨⟨a, ha_adj⟩, fun hc => h_p_not (hc ▸ ha_s_mem')⟩
      left_inv := by intro x; ext; rfl
      right_inv := by intro x; ext; rfl
    }
    have h_card_G : Fintype.card (G.neighborSet w) = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic w]
    have h_sum := Fintype.card_congr e_split
    rw [Fintype.card_sum, h_left, Fintype.card_congr e_right] at h_sum
    rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
    omega

  have h_deg_q' : (G.induce s').degree ⟨q, hq_s'⟩ = 2 := by
    rw [← hq_two]
    rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
    apply Fintype.card_congr
    exact {
      toFun := fun ⟨⟨a, ha_s_mem'⟩, ha_adj⟩ =>
        ⟨⟨a, by
          have ha_or : a ∈ C ∨ a ∈ ({q} : Set V) := ha_s_mem'
          rcases ha_or with ha_C | ha_q
          · rw [hs_eq]
            exact Set.mem_union_left S ha_C
          · exfalso
            have ha_eq : a = q := Set.mem_singleton_iff.mp ha_q
            have : G.Adj q q := ha_eq ▸ ha_adj
            exact G.irrefl this⟩, ha_adj⟩
      invFun := fun ⟨⟨a, ha_s_mem⟩, ha_adj⟩ =>
        ⟨⟨a, by
          have ha_or : a ∈ C ∨ a ∈ S := by
            have h : a ∈ s := ha_s_mem
            rwa [hs_eq] at h
          rcases ha_or with ha_C | ha_S
          · exact Set.mem_union_left {q} ha_C
          · exfalso
            have ha_pq : a = p ∨ a = q := by
              have h := ha_S
              rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
            rcases ha_pq with hap | haq
            · have : G.Adj q p := hap ▸ ha_adj
              exact hnadj_pq this.symm
            · have : G.Adj q q := haq ▸ ha_adj
              exact G.irrefl this⟩, ha_adj⟩
      left_inv := by intro x; ext; rfl
      right_inv := by intro x; ext; rfl
    }
  have h_sub : s' ⊆ s := by
    intro x hx
    rcases hx with hxC | hxq
    · rw [hs_eq]
      exact Set.mem_union_left S hxC
    · rw [hs_eq]
      have hq_eq : x = q := Set.mem_singleton_iff.mp hxq
      subst hq_eq
      exact Set.mem_union_right C hq_S

  have h_card_le : Fintype.card ↥s' ≤ Fintype.card ↥s := by
    classical
    rw [← Set.toFinset_card, ← Set.toFinset_card]
    refine Finset.card_le_card ?_
    intro x hx
    rw [Set.mem_toFinset] at hx ⊢
    exact h_sub hx

  let gadget' : TwoAttachmentGadget G := {
    s := s'
    p := w
    q := q
    hp_mem := hw_s'
    hq_mem := hq_s'
    h_ne := hw_ne_q
    h_proper := h_proper'
    h_deg_p := by convert h_deg_w'
    h_deg_q := by convert h_deg_q'
    h_deg_rest := by
      intro v hv_w hv_q
      convert h_deg_rest' v hv_w hv_q
    h_sealed := h_sealed'
    h_size := by
      have h_le : 2 * Fintype.card ↥s' ≤ Fintype.card V + 2 := by
        omega  -- using h_card_le : Fintype.card s' ≤ Fintype.card s
      convert h_le using 2
      exact fintype_card_eq _ _
  }
  refine ⟨gadget', ?_⟩

  -- Interior nonemptiness: q has 2 neighbors in C; at least one is not w
  have h_card_2 : ((G.induce s).neighborFinset ⟨q, hq_mem⟩).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hq_two]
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

set_option linter.unusedSectionVars false in
/-- Any closed walk in an induced subgraph G[C] lifts to a valid closed walk in G
    with the same length, preserving the cycle property. -/
lemma walk_induce_to_G_cycle {C : Set V} {u : C} (W : (G.induce C).Walk u u) :
    ∃ (W_G : G.Walk (u : V) (u : V)), W_G.length = W.length ∧
      (W.IsCycle → W_G.IsCycle) := by
  have h_valid : ∀ d ∈ W.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
    intro d _hd
    exact d.adj
  let W_G := walk_lift_to_G Subtype.val W h_valid
  refine ⟨W_G, walk_lift_to_G_length Subtype.val W h_valid, ?_⟩
  intro h_cyc
  exact walk_lift_to_G_isCycle Subtype.val W (fun _ _ _ _ h => Subtype.val_injective h) h_valid h_cyc

lemma card_le_card_of_subset_three {α : Type*} [DecidableEq α] {s : Finset α}
    (u1 u2 u3 : α) (h12 : u1 ≠ u2) (h13 : u1 ≠ u3) (h23 : u2 ≠ u3)
    (h1 : u1 ∈ s) (h2 : u2 ∈ s) (h3 : u3 ∈ s) : 3 ≤ s.card := by
  have h_sub : {u1, u2, u3} ⊆ s := by
    intro x hx
    simp only [Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl <;> assumption
  have h_card : ({u1, u2, u3} : Finset α).card = 3 := by
    simp [h12, h13, h23]
  rw [← h_card]
  exact Finset.card_le_card h_sub

set_option linter.unusedSectionVars false in
/-- If a vertex's induced-subgraph degree equals its full graph degree, every
    one of its graph-neighbors already lies in the induced set. -/
lemma neighbor_mem_of_degree_eq {C : Set V} {x : V} (hx_mem : x ∈ C)
    (h_eq : (G.induce C).degree ⟨x, hx_mem⟩ = G.degree x) :
    ∀ z, G.Adj x z → z ∈ C := by
  let H := G.induce C
  intro z hz
  by_contra hz_notin
  let f : C ↪ V := ⟨Subtype.val, Subtype.val_injective⟩
  let mapped := (H.neighborFinset ⟨x, hx_mem⟩).map f
  have h_sub : mapped ⊆ G.neighborFinset x := by
    intro y hy
    simp only [mapped, f, Finset.mem_map] at hy
    obtain ⟨⟨y', hy'_mem⟩, hy'_adj, rfl⟩ := hy
    exact (G.mem_neighborFinset x y').mpr ((H.mem_neighborFinset ⟨x, hx_mem⟩ ⟨y', hy'_mem⟩).mp hy'_adj)
  have h_card_img : mapped.card = (H.neighborFinset ⟨x, hx_mem⟩).card :=
    Finset.card_map f
  have h_z_notin_img : z ∉ mapped := by
    simp only [mapped, f, Finset.mem_map]
    rintro ⟨⟨y', hy'_mem⟩, -, rfl⟩
    exact hz_notin hy'_mem
  have h_ssub : mapped ⊂ G.neighborFinset x :=
    ⟨h_sub, fun h => h_z_notin_img (h ((G.mem_neighborFinset x z).mpr hz))⟩
  have h_card_lt := Finset.card_lt_card h_ssub
  rw [h_card_img, SimpleGraph.card_neighborFinset_eq_degree,
      SimpleGraph.card_neighborFinset_eq_degree] at h_card_lt
  rw [h_eq] at h_card_lt
  exact (lt_irrefl _) h_card_lt

set_option linter.unusedSectionVars false in
/-- **Shared bridge-pendant lemma** (needed by both `minimal_ce_no_cut_vertex`'s
    stuck `n_C = 1` branch, and by `minimal_ce_bridgeless`).

    If `C` is a proper, nonempty vertex set that is sealed against everything
    except a single boundary vertex `v0` via a single edge `v0–w` (`w ∈ C`),
    every vertex of `C` other than `w` has full degree 3 while `w` itself
    has degree 2 within `G.induce C` — i.e. `C` is a "pendant" component
    hanging off `v0` by exactly one edge — and `2 * |C| < |V|`, then this
    cannot happen in a minimal counterexample. -/
theorem pendant_component_impossible
    {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h_min : IsCubicMinimalCounterExample G)
    (C : Set V)[Fintype C]
    (h_proper : C ≠ Set.univ) (v0 w : V) (hw_mem : w ∈ C) (hv0_notin : v0 ∉ C)
    (hadj : G.Adj w v0)
    (h_sealed : ∀ x ∈ C, ∀ z, G.Adj x z → z ∉ C → z = v0)
    (h_deg_w : (G.induce C).degree (⟨w, hw_mem⟩ : C) = 2)
    (h_deg_rest : ∀ x : C, (x : V) ≠ w → (G.induce C).degree x = 3)
    (h_card_le : 2 * Fintype.card C < Fintype.card V):
    False := by
  classical
  let w_C : C := ⟨w, hw_mem⟩
  let H := G.induce C

  -- 1. Degree-sum parity: ∑ deg = 2 * |E(H)| forces |C| to be odd and ≥ 5
  have h_split : ∑ v : C, H.degree v = H.degree w_C + ∑ v ∈ Finset.univ.erase w_C, H.degree v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w_C)]
  rw [h_deg_w] at h_split

  have h_rest_sum : ∑ v ∈ Finset.univ.erase w_C, H.degree v = 3 * (Fintype.card C - 1) := by
    have h_const : ∀ v ∈ Finset.univ.erase w_C, H.degree v = 3 := by
      intro v hv
      have hne : (v : V) ≠ w := by
        intro heq
        have : v = w_C := Subtype.ext heq
        exact (Finset.mem_erase.mp hv).1 this
      exact h_deg_rest v hne
    rw [Finset.sum_congr rfl h_const, Finset.sum_const, nsmul_eq_mul]
    rw [Finset.card_erase_of_mem (Finset.mem_univ w_C), Finset.card_univ]
    rw [mul_comm]
    congr 1
  rw [h_rest_sum] at h_split

  have h_handshake : ∑ v : C, H.degree v = 2 * H.edgeFinset.card :=
    H.sum_degrees_eq_twice_card_edges

  have h_parity : 2 * H.edgeFinset.card = 2 + 3 * (Fintype.card C - 1) := by
    rw [← h_handshake, h_split]

  have h_pos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨w_C⟩

  have h_card_odd : Fintype.card C % 2 = 1 := by
    omega

  -- 2. Extract the two distinct neighbors a_C, b_C of w inside C
  have h_w_card2 : (H.neighborFinset w_C).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree]
    exact h_deg_w

  obtain ⟨a_C, ha_adj, b_C, hb_adj, hab_ne⟩ :
      ∃ u ∈ H.neighborFinset w_C, ∃ v ∈ H.neighborFinset w_C, u ≠ v := by
    have h_lt : 1 < (H.neighborFinset w_C).card := by rw [h_w_card2]; decide
    obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp h_lt
    exact ⟨u, hu, v, hv, hne⟩

  let a : V := a_C.1
  let b : V := b_C.1
  have ha_C : a ∈ C := a_C.2
  have hb_C : b ∈ C := b_C.2
  have ha_H_adj : H.Adj w_C a_C := (H.mem_neighborFinset w_C a_C).mp ha_adj
  have hb_H_adj : H.Adj w_C b_C := (H.mem_neighborFinset w_C b_C).mp hb_adj

  have ha_ne_w : a ≠ w := by
    rintro rfl
    exact H.loopless.irrefl w_C ha_H_adj

  have hb_ne_w : b ≠ w := by
    rintro rfl
    exact H.loopless.irrefl w_C hb_H_adj

  have hab_val_ne : a ≠ b := by
    intro h
    exact hab_ne (Subtype.ext h)

  -- 3. Construct the double-cover graph D on C × Fin 2
  let D_verts := C × Fin 2
  have : Fintype D_verts := inferInstance
  have : DecidableEq D_verts := inferInstance

  let G_double : SimpleGraph D_verts := {
    Adj := fun ⟨u, i⟩ ⟨v, j⟩ => (i = j ∧ H.Adj u v) ∨ (i ≠ j ∧ u = w_C ∧ v = w_C)
    symm := ⟨by
      rintro ⟨u, i⟩ ⟨v, j⟩ (⟨hij, hadj⟩ | ⟨hij, rfl, rfl⟩)
      · left; exact ⟨hij.symm, hadj.symm⟩
      · right; exact ⟨hij.symm, rfl, rfl⟩⟩
    loopless := ⟨by
      rintro ⟨u, i⟩ (⟨-, hadj⟩ | ⟨hij, -, -⟩)
      · exact H.loopless.irrefl u hadj
      · exact hij rfl⟩
  }

  -- 4. Check that every vertex in G_double has degree at least 3
  have h_min_deg_double : ∀ v : D_verts, 3 ≤ G_double.degree v := by
    rintro ⟨x, i⟩
    rw [SimpleGraph.degree]
    by_cases hx_w : x = w_C
    · -- Vertex is w: its neighbors in G_double are its 2 neighbors in H plus w in the other copy
      subst hx_w
      have h_lt : 1 < (H.neighborFinset w_C).card := by rw [h_w_card2]; decide
      obtain ⟨u, hu, v, hv, hne⟩ := Finset.one_lt_card.mp h_lt
      let other_i : Fin 2 := match i with
        | ⟨0, _⟩ => ⟨1, by decide⟩
        | ⟨1, _⟩ => ⟨0, by decide⟩

      have h_other_ne : other_i ≠ i := by
        fin_cases i <;> decide

      let n1 : D_verts := ⟨u, i⟩
      let n2 : D_verts := ⟨v, i⟩
      let n3 : D_verts := ⟨w_C, other_i⟩

      have hn1_adj : n1 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; left
        exact ⟨rfl, (H.mem_neighborFinset w_C u).mp hu⟩
      have hn2_adj : n2 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; left
        exact ⟨rfl, (H.mem_neighborFinset w_C v).mp hv⟩
      have hn3_adj : n3 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; right
        exact ⟨h_other_ne.symm, rfl, rfl⟩

      have h12 : n1 ≠ n2 := by
        intro h
        have : u = v := congrArg (fun p : D_verts => p.1) h
        exact hne this
      have h13 : n1 ≠ n3 := by
        intro h
        have : i = other_i := congrArg (fun p : D_verts => p.2) h
        exact h_other_ne this.symm
      have h23 : n2 ≠ n3 := by
        intro h
        have : i = other_i := congrArg (fun p : D_verts => p.2) h
        exact h_other_ne this.symm

      exact card_le_card_of_subset_three n1 n2 n3 h12 h13 h23 hn1_adj hn2_adj hn3_adj

    · -- Vertex is not w: it has 3 neighbors inside its own copy of H
      have hx_ne_val : (x : V) ≠ w := by
        rintro rfl
        exact hx_w (Subtype.ext rfl)
      have h_deg3 : (H.neighborFinset x).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact h_deg_rest x hx_ne_val

      let emb : H.neighborFinset x → D_verts := fun ⟨u, _⟩ => ⟨u, i⟩
      have h_emb_adj : ∀ u : H.neighborFinset x, emb u ∈ G_double.neighborFinset ⟨x, i⟩ := by
        rintro ⟨u, hu⟩
        rw [G_double.mem_neighborFinset]; left
        exact ⟨rfl, (H.mem_neighborFinset x u).mp hu⟩
      have h_emb_inj : Function.Injective emb := by
        rintro ⟨u1, h1⟩ ⟨u2, h2⟩ heq
        dsimp [emb] at heq
        have : u1 = u2 := congrArg Prod.fst heq
        exact Subtype.ext this

      have h_le := Finset.card_le_card_of_injOn (s := Finset.univ) emb
          (fun u _ => h_emb_adj u) (fun _ _ _ _ h => h_emb_inj h)
      have h_univ_card : (Finset.univ : Finset ↥(H.neighborFinset x)).card = (H.neighborFinset x).card := by
        rw [Finset.card_univ, Fintype.card_coe]
      rw [h_univ_card, h_deg3] at h_le
      exact h_le

 -- 5. Card identity and strict inequality bound
  have h_card_D : Fintype.card D_verts = 2 * Fintype.card C := by
    have h_equiv : D_verts ≃ Fin 2 × C := Equiv.prodComm C (Fin 2)
    rw [Fintype.card_congr h_equiv]
    rw [Fintype.card_prod, Fintype.card_fin]

  have h_card_lt : Fintype.card D_verts < Fintype.card V := by
    rw [h_card_D]
    exact h_card_le

  -- 6. Minimality of G forces G_double to contain a dyadic cycle
  have h_min_deg : @MinDegreeThree D_verts _ G_double (fun a b => Classical.propDecidable (G_double.Adj a b)) := by
    intro v
    have h := h_min_deg_double v
    convert h using 2

  have h_not_avoids : ¬ AvoidsDyadic (cycle_lengths G_double) :=
    h_min.left.right.right D_verts G_double h_card_lt h_min_deg

  rw [AvoidsDyadic] at h_not_avoids
  push Not at h_not_avoids
  obtain ⟨ℓ, ⟨⟨v_start, i_start⟩, C_dyad, hC_cycle, hC_len_eq⟩, k, rfl⟩ := h_not_avoids

  -- 7. Any cycle in G_double must stay strictly within one copy of C (cannot cross the bridge)
  have h_bridge_not_mem : s((⟨w_C, (0 : Fin 2)⟩ : D_verts), (⟨w_C, (1 : Fin 2)⟩ : D_verts)) ∉ C_dyad.edges := by
    intro h_mem
    let e_b := s((⟨w_C, (0 : Fin 2)⟩ : D_verts), (⟨w_C, (1 : Fin 2)⟩ : D_verts))
    have h_nodup := hC_cycle.edges_nodup
    have h_count_one : C_dyad.edges.count e_b = 1 :=
      List.count_eq_one_of_mem h_nodup h_mem

    -- Parity of fiber crossings along any walk
    have h_parity : ∀ {u v : D_verts} (p : G_double.Walk u v),
        (u.2.1 + v.2.1 + p.edges.count e_b) % 2 = 0 := by
      intro u v p
      induction p with
      | nil => simp [← two_mul]
      | @cons x y z hadj tail ih =>
        rw [SimpleGraph.Walk.edges_cons, List.count_cons]
        by_cases h_cross : x.2 = y.2
        · have he_ne : s(x, y) ≠ e_b := by
            intro heq
            rw [Sym2.eq_iff] at heq
            rcases heq with ⟨hx, hy⟩ | ⟨hx, hy⟩
            · have h0 : x.2 = (0 : Fin 2) := congrArg Prod.snd hx
              have h1 : y.2 = (1 : Fin 2) := congrArg Prod.snd hy
              rw [h0, h1] at h_cross
              exact Fin.zero_ne_one h_cross
            · have h1 : x.2 = (1 : Fin 2) := congrArg Prod.snd hx
              have h0 : y.2 = (0 : Fin 2) := congrArg Prod.snd hy
              rw [h1, h0] at h_cross
              exact Fin.zero_ne_one.symm h_cross
          rw [ite_eq_right (fun h => he_ne (by simpa using h))]
          rw [h_cross]
          exact ih
        · have he_eq : s(x, y) = e_b := by
            rcases hadj with ⟨heq, -⟩ | ⟨-, hu, hv⟩
            · contradiction
            · have hu1_eq : x = (w_C, x.2) := Prod.ext hu rfl
              have hi1_eq : y = (w_C, y.2) := Prod.ext hv rfl
              rw [hu1_eq, hi1_eq, Sym2.eq_iff]
              generalize hi : x.2 = i
              generalize hj : y.2 = j
              fin_cases i <;> fin_cases j
              · exfalso; exact h_cross (hi.trans hj.symm)
              · left; exact ⟨by congr, by congr⟩
              · right; exact ⟨by congr, by congr⟩
              · exfalso; exact h_cross (hi.trans hj.symm)
          rw [ite_eq_left (by simpa using he_eq)]
          have hx := x.2.isLt
          have hy := y.2.isLt
          have hne : x.2.val ≠ y.2.val := fun h => h_cross (Fin.ext h)
          omega

    have h_closed := h_parity C_dyad
    omega

  -- 8. Lift the dyadic cycle from copy 0 (or 1) back into G
  have h_valid : ∀ d ∈ C_dyad.darts, G.Adj d.toProd.1.1.1 d.toProd.2.1.1 := by
    intro d hd
    have hd_edge : d.edge ∈ C_dyad.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hadj := C_dyad.adj_of_mem_edges hd_edge
    rcases hadj with ⟨hij, hadj_H⟩ | ⟨hij, hu_w, hv_w⟩
    · exact hadj_H
    · exfalso
      apply h_bridge_not_mem
      have h_edge : d.edge = s(d.toProd.1, d.toProd.2) := rfl
      rw [h_edge] at hd_edge
      have h_eq_bridge : s(d.toProd.1, d.toProd.2) = s((⟨w_C, 0⟩ : D_verts), (⟨w_C, 1⟩ : D_verts)) := by
        have hu1_eq : d.toProd.1 = (w_C, d.toProd.1.2) := Prod.ext hu_w rfl
        have hi1_eq : d.toProd.2 = (w_C, d.toProd.2.2) := Prod.ext hv_w rfl
        rw [hu1_eq, hi1_eq, Sym2.eq_iff]
        generalize hi : d.toProd.1.2 = i
        generalize hj : d.toProd.2.2 = j
        fin_cases i <;> fin_cases j
        · exfalso; exact hij (hi.trans hj.symm)
        · left
          dsimp only
          exact ⟨by congr, by congr⟩
        · right
          dsimp only
          exact ⟨by congr, by congr⟩
        · exfalso; exact hij (hi.trans hj.symm)
      rwa [← h_eq_bridge]

  let proj : D_verts → V := fun ⟨u, _⟩ => u.1

  -- Any edge in C_dyad preserves the Fin 2 layer coordinate
  have h_layer_step : ∀ d ∈ C_dyad.darts, d.toProd.1.2 = d.toProd.2.2 := by
    intro d hd
    have hd_edge : d.edge ∈ C_dyad.edges := List.mem_map.mpr ⟨d, hd, rfl⟩
    have hadj := C_dyad.adj_of_mem_edges hd_edge
    rcases hadj with ⟨hij, -⟩ | ⟨hij, hu_w, hv_w⟩
    · exact hij
    · exfalso
      apply h_bridge_not_mem
      have h_edge : d.edge = s(d.toProd.1, d.toProd.2) := rfl
      rw [h_edge] at hd_edge
      have h_eq_bridge : s(d.toProd.1, d.toProd.2) = s((⟨w_C, 0⟩ : D_verts), (⟨w_C, 1⟩ : D_verts)) := by
        have hu1_eq : d.toProd.1 = (w_C, d.toProd.1.2) := Prod.ext hu_w rfl
        have hi1_eq : d.toProd.2 = (w_C, d.toProd.2.2) := Prod.ext hv_w rfl
        rw [hu1_eq, hi1_eq, Sym2.eq_iff]
        generalize hi : d.toProd.1.2 = i
        generalize hj : d.toProd.2.2 = j
        fin_cases i <;> fin_cases j
        · exfalso; exact hij (hi.trans hj.symm)
        · left; exact ⟨by congr, by congr⟩
        · right; exact ⟨by congr, by congr⟩
        · exfalso; exact hij (hi.trans hj.symm)
      rwa [← h_eq_bridge]

  -- Every vertex in the cycle has the same Fin 2 layer as the start vertex
  have h_const_layer :
      ∀ {u v : D_verts} (w : SimpleGraph.Walk G_double u v),
        (∀ d ∈ w.darts, d.toProd.1.2 = d.toProd.2.2) →
        ∀ z ∈ w.support, z.2 = u.2 := by
    intro u v w
    induction w with
    | nil =>
      intro _ z hz
      simp only [SimpleGraph.Walk.support_nil, List.mem_singleton] at hz
      rw [hz]
    | @cons x y z hadj tail ih =>
      intro h_darts a ha
      have h_head : x.2 = y.2 :=
        h_darts ⟨(x, y), hadj⟩ (by simp [SimpleGraph.Walk.darts_cons])
      simp only [SimpleGraph.Walk.support_cons, List.mem_cons] at ha
      rcases ha with rfl | ha'
      · rfl
      · have h_tail_darts : ∀ d ∈ tail.darts, d.toProd.1.2 = d.toProd.2.2 := fun d hd =>
          h_darts d (by simp [SimpleGraph.Walk.darts_cons, hd])
        rw [ih h_tail_darts a ha', ← h_head]

  have h_inj_on_C : ∀ x y : D_verts, x ∈ C_dyad.support → y ∈ C_dyad.support → proj x = proj y → x = y := by
    intro x y hx hy h_proj
    have hx_layer := h_const_layer C_dyad h_layer_step x hx
    have hy_layer := h_const_layer C_dyad h_layer_step y hy
    ext
    · exact h_proj
    · rw [hx_layer, hy_layer]

  let C_G : G.Walk (v_start.1 : V) (v_start.1 : V) := walk_lift_to_G proj C_dyad h_valid

  have hCG_cycle : C_G.IsCycle :=
    walk_lift_to_G_isCycle proj C_dyad
      (fun x hx y hy h => h_inj_on_C x y hx hy h)
      h_valid hC_cycle

  have hCG_len : C_G.length = 2 ^ k := by
    rw [walk_lift_to_G_length proj C_dyad h_valid, hC_len_eq]

  -- Contradiction to G avoiding dyadic cycles
  exact h_min.1.2.1 (2 ^ k) ⟨v_start.1, C_G, hCG_cycle, hCG_len⟩ ⟨k, rfl⟩


set_option linter.unusedSectionVars false in
/--
Sub-Goal 1: An internal path connecting ports p and q inside the gadget always exists.
-/
lemma TwoAttachmentGadget.exists_internal_path
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G) :
    ∃ (w : G.Walk E.p E.q), w.IsPath ∧ (∀ x ∈ w.support, x ∈ E.s) := by
  classical
  let p_s : E.s := ⟨E.p, E.hp_mem⟩
  let q_s : E.s := ⟨E.q, E.hq_mem⟩

  -- We prove that p and q are connected in the induced subgraph G.induce E.s
  by_cases h_reach : (G.induce E.s).Reachable p_s q_s
  · -- Case 1: Reachable in G[E.s]. Mathlib gives an induced path, which lifts to G.
    obtain ⟨w_ind⟩ := h_reach
    let path_ind := w_ind.toPath
    have h_valid : ∀ d ∈ path_ind.val.darts, G.Adj d.toProd.1.1 d.toProd.2.1 := by
      intro d _hd
      exact d.adj
    let w_G : G.Walk E.p E.q := walk_lift_to_G Subtype.val path_ind.val h_valid
    refine ⟨w_G, ?_, ?_⟩
    · -- Prove w_G is a simple path via walk_lift_to_G_edges/support
      have h_sup : w_G.support = path_ind.val.support.map Subtype.val :=
        walk_lift_to_G_support Subtype.val path_ind.val h_valid
      have h_edges : w_G.edges = path_ind.val.edges.map (Sym2.map Subtype.val) :=
        walk_lift_to_G_edges Subtype.val path_ind.val h_valid
      constructor
      · rw [SimpleGraph.Walk.isTrail_def, h_edges]
        exact List.Nodup.map (Sym2.map.injective Subtype.val_injective) path_ind.2.edges_nodup
      · rw [h_sup]
        exact List.Nodup.map Subtype.val_injective path_ind.2.support_nodup
    · -- Prove support is contained in E.s
      intro x hx
      have h_sup : w_G.support = path_ind.val.support.map Subtype.val :=
        walk_lift_to_G_support Subtype.val path_ind.val h_valid
      rw [h_sup] at hx
      obtain ⟨y, -, rfl⟩ := List.mem_map.mp hx
      exact y.property

  · -- Case 2: p and q are NOT reachable in G[E.s].
    -- Define the connected component of p within G[E.s]
    let C_p : Set V := {x | ∃ hx : x ∈ E.s, (G.induce E.s).Reachable p_s ⟨x, hx⟩}
    have hp_in_Cp : E.p ∈ C_p := ⟨E.hp_mem, SimpleGraph.Reachable.refl p_s⟩
    have hq_not_Cp : E.q ∉ C_p := by
      intro h_in
      rcases h_in with ⟨hq_s, h_reach_q⟩
      -- p_s and ⟨E.q, hq_s⟩ are reachable, which implies Reachable p_s q_s
      have : (⟨E.q, hq_s⟩ : E.s) = q_s := Subtype.ext rfl
      rw [this] at h_reach_q
      exact h_reach h_reach_q

    -- Extract external neighbor of p
    have hP1 : E.extP G = 1 := TwoAttachmentGadget.extP_eq_one G E h_min
    obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ :=
      E.exists_unique_ext_neighbor_p G hP1

    have hu_p_notin_Cp : u_p ∉ C_p := fun ⟨hu_p_s, _⟩ => hu_p_notin hu_p_s

    have h_proper_Cp : C_p ≠ Set.univ := fun h =>
      hu_p_notin_Cp (h ▸ Set.mem_univ u_p)

    -- Show C_p is sealed to everything except u_p
    have h_sealed_Cp : ∀ x ∈ C_p, ∀ z, G.Adj x z → z ∉ C_p → z = u_p := by
      intro x ⟨hx_s, hx_reach⟩ z hz_adj hz_notin_Cp
      by_cases hz_s : z ∈ E.s
      · -- If z ∈ E.s, then x and z are adjacent in G[E.s], making z reachable, contradiction
        exfalso
        have hadj_ind : (G.induce E.s).Adj ⟨x, hx_s⟩ ⟨z, hz_s⟩ := hz_adj
        have hz_reach : (G.induce E.s).Reachable p_s ⟨z, hz_s⟩ :=
          hx_reach.trans hadj_ind.reachable
        exact hz_notin_Cp ⟨hz_s, hz_reach⟩
      · -- If z ∉ E.s, by gadget boundary condition, x must be p or q
        have hx_pq : x = E.p ∨ x = E.q :=
          E.mem_pq_of_adj_not_mem_s G hz_s hx_s hz_adj.symm
        rcases hx_pq with rfl | rfl
        · exact hu_p_uniq z hz_adj hz_s
        · exact False.elim (hq_not_Cp ⟨hx_s, hx_reach⟩)

    -- Degree of p in G[C_p] is 2
    have h_deg_p_Cp : (G.induce C_p).degree ⟨E.p, hp_in_Cp⟩ = 2 := by
      have e_iso : (G.induce C_p).neighborSet ⟨E.p, hp_in_Cp⟩ ≃
                   (G.induce E.s).neighborSet p_s := {
        toFun := fun ⟨⟨w, hw_Cp⟩, hw_adj⟩ =>
          ⟨⟨w, hw_Cp.1⟩, hw_adj⟩
        invFun := fun ⟨⟨w, hw_s⟩, hw_adj⟩ =>
          have hw_reach : (G.induce E.s).Reachable p_s ⟨w, hw_s⟩ :=
            (SimpleGraph.Adj.reachable hw_adj)
          ⟨⟨w, ⟨hw_s, hw_reach⟩⟩, hw_adj⟩
        left_inv := by intro _; ext; rfl
        right_inv := by intro _; ext; rfl
      }
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      rw [Fintype.card_congr e_iso]
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact E.h_deg_p

    -- Degree of all other vertices in G[C_p] is 3
    have h_deg_rest_Cp : ∀ x : C_p, (x : V) ≠ E.p → (G.induce C_p).degree x = 3 := by
      intro ⟨x, hx_s, hx_reach⟩ hx_ne_p
      have hx_ne_q : x ≠ E.q := by
        rintro rfl
        exact hq_not_Cp ⟨hx_s, hx_reach⟩
      have e_iso : (G.induce C_p).neighborSet ⟨x, ⟨hx_s, hx_reach⟩⟩ ≃
                   (G.induce E.s).neighborSet ⟨x, hx_s⟩ := {
        toFun := fun ⟨⟨w, hw_Cp⟩, hw_adj⟩ =>
          ⟨⟨w, hw_Cp.1⟩, hw_adj⟩
        invFun := fun ⟨⟨w, hw_s⟩, hw_adj⟩ =>
          have hw_adj_ind : (G.induce E.s).Adj ⟨x, hx_s⟩ ⟨w, hw_s⟩ := hw_adj
          have hw_reach : (G.induce E.s).Reachable p_s ⟨w, hw_s⟩ :=
            hx_reach.trans hw_adj_ind.reachable
          ⟨⟨w, ⟨hw_s, hw_reach⟩⟩, hw_adj⟩
        left_inv := by intro _; ext; rfl
        right_inv := by intro _; ext; rfl
      }
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      rw [Fintype.card_congr e_iso]
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact E.h_deg_rest ⟨x, hx_s⟩ hx_ne_p hx_ne_q

    -- Pendant component contradiction
    exfalso
    have h_pendant := pendant_component_impossible G h_min C_p h_proper_Cp u_p E.p
      hp_in_Cp hu_p_notin_Cp hu_p_adj h_sealed_Cp
    apply h_pendant
    · convert h_deg_p_Cp using 1
    · intro ⟨x, hx_Cp⟩ hx_ne
      have h := h_deg_rest_Cp ⟨x, hx_Cp⟩ hx_ne
      convert h using 1
    · -- Goal: 2 * Fintype.card C_p < Fintype.card V
      -- Sharper margin: C_p misses q AND q's two G[E.s]-neighbors (3 vertices, not 1)
      have hq_card2 : ((G.induce E.s).neighborFinset q_s).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree]
        exact E.h_deg_q
      obtain ⟨q1, q2, hq12_ne, hq_eq⟩ := Finset.card_eq_two.mp hq_card2
      have hq1_adj : (G.induce E.s).Adj q_s q1 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp (hq_eq ▸ Finset.mem_insert_self q1 {q2})
      have hq2_adj : (G.induce E.s).Adj q_s q2 :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp
          (hq_eq ▸ Finset.mem_insert_of_mem (Finset.mem_singleton_self q2))

      -- q1, q2 unreachable from p, exactly like q (else q would be reachable via them)
      have hq1_notCp : (q1 : V) ∉ C_p := by
        rintro ⟨hq1_s, hq1_reach⟩
        have hq1_eq : (⟨(q1 : V), hq1_s⟩ : E.s) = q1 := Subtype.ext rfl
        exact h_reach (hq1_reach.trans (hq1_eq ▸ hq1_adj.symm).reachable)
      have hq2_notCp : (q2 : V) ∉ C_p := by
        rintro ⟨hq2_s, hq2_reach⟩
        have hq2_eq : (⟨(q2 : V), hq2_s⟩ : E.s) = q2 := Subtype.ext rfl
        exact h_reach (hq2_reach.trans (hq2_eq ▸ hq2_adj.symm).reachable)

      -- q, q1, q2 : three pairwise-distinct elements of E.s \ C_p
      have hq1_ne_q : (q1 : V) ≠ E.q := fun h => by
        have h_eq : q1 = q_s := Subtype.ext h
        exact (G.induce E.s).loopless.irrefl q_s (h_eq ▸ hq1_adj.symm)
      have hq2_ne_q : (q2 : V) ≠ E.q := fun h => by
        have h_eq : q2 = q_s := Subtype.ext h
        exact (G.induce E.s).loopless.irrefl q_s (h_eq ▸ hq2_adj.symm)
      have hq12_ne_val : (q1 : V) ≠ (q2 : V) := fun h => hq12_ne (Subtype.ext h)

      have h_three : ({E.q, (q1 : V), (q2 : V)} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hq12_ne_val]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨hq1_ne_q.symm, hq2_ne_q.symm⟩

      have h_three_sub : ({E.q, (q1 : V), (q2 : V)} : Finset V) ⊆ E.s.toFinset \ C_p.toFinset := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rw [Finset.mem_sdiff, Set.mem_toFinset, Set.mem_toFinset]
        rcases hx with rfl | rfl | rfl
        · exact ⟨E.hq_mem, hq_not_Cp⟩
        · exact ⟨q1.2, hq1_notCp⟩
        · exact ⟨q2.2, hq2_notCp⟩

      have h_card_Cp_le : Fintype.card C_p + 3 ≤ Fintype.card E.s := by
        have h1 := Finset.card_le_card h_three_sub
        rw [h_three] at h1
        have h2 : (E.s.toFinset \ C_p.toFinset).card = E.s.toFinset.card - C_p.toFinset.card :=
          Finset.card_sdiff_of_subset (fun x hx => by
            rw [Set.mem_toFinset] at hx ⊢
            exact hx.1)
        rw [h2, Set.toFinset_card, Set.toFinset_card] at h1
        omega

      have h_size := E.h_size
      omega

/-- In the ext = 1 regime, any chord from an attachment port `p` to an external vertex `b`
    must already be the very first edge of `w_ext`. -/

lemma TwoAttachmentGadget.port_external_chord_in_wext_edges
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_len_ge2 : 2 ≤ w_ext.length)
    (b : V) (hadj : G.Adj E.p b) (hb_notin_s : b ∉ E.s) :
    s(E.p, b) ∈ w_ext.edges := by
  have hP1 : E.extP G = 1 := TwoAttachmentGadget.extP_eq_one G E h_min
  obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ :=
    E.exists_unique_ext_neighbor_p G hP1
  have hb_eq_up : b = u_p := hu_p_uniq b hadj hb_notin_s

  have h_decomp :
      ∀ {x y : V} (w : G.Walk x y), 1 ≤ w.length →
        ∃ (v : V) (hadj : G.Adj x v) (tail : G.Walk v y), w = SimpleGraph.Walk.cons hadj tail := by
    intro x y w
    cases w with
    | nil =>
      intro h_len
      dsimp [SimpleGraph.Walk.length] at h_len
      omega
    | cons hadj tail =>
      intro _
      exact ⟨_, hadj, tail, rfl⟩

  obtain ⟨v, hadj_pv, tail, hw_cons⟩ := h_decomp w_ext (by omega)

  have h_first_edge : s(E.p, v) ∈ w_ext.edges := by
    subst hw_cons
    rw [SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_self ..

  have hv_in_supp : v ∈ w_ext.support := by
    subst hw_cons
    rw [SimpleGraph.Walk.support_cons]
    exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support tail)

  have hv_notin_s : v ∉ E.s := by
    intro hv_s
    have hv_diff := hw_ext_supp v hv_in_supp
    refine hv_diff ⟨hv_s, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨hadj_pv.ne.symm, ?_⟩
    intro heq
    subst heq
    -- v = E.q, so tail goes from E.q to E.q.
    -- Path property forces tail to be nil (no duplicate vertices).
    have h_tail_len_zero : tail.length = 0 := by
      subst hw_cons
      have h_nodup := hw_ext_path.support_nodup
      rw [SimpleGraph.Walk.support_cons] at h_nodup
      cases tail with
      | nil => rfl
      | cons hadj_q_w rest =>
        exfalso
        rw [SimpleGraph.Walk.support_cons] at h_nodup
        have h_nodup_tail := (List.nodup_cons.mp h_nodup).2
        have hq_not_in_rest := (List.nodup_cons.mp h_nodup_tail).1
        have hq_in_rest : E.q ∈ rest.support := SimpleGraph.Walk.end_mem_support rest
        exact hq_not_in_rest hq_in_rest
    have h_len1 : w_ext.length = 1 := by
      subst hw_cons
      dsimp [SimpleGraph.Walk.length]
      omega
    omega

  have hv_eq_up : v = u_p := hu_p_uniq v hadj_pv hv_notin_s
  rw [hb_eq_up, ← hv_eq_up]
  exact h_first_edge

/-- Symmetrically, any chord from attachment port `q` to an external vertex `a`
    must already be the last edge of `w_ext`. -/
lemma TwoAttachmentGadget.port_q_external_chord_in_wext_edges
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_len_ge2 : 2 ≤ w_ext.length)
    (a : V) (hadj : G.Adj E.q a) (ha_notin_s : a ∉ E.s) :
    s(E.q, a) ∈ w_ext.edges := by
  have hQ1 : E.extQ G = 1 := TwoAttachmentGadget.extQ_eq_one G E h_min
  obtain ⟨u_q, hu_q_adj, hu_q_notin, hu_q_uniq⟩ :=
    E.exists_unique_ext_neighbor_q G hQ1
  have ha_eq_uq : a = u_q := hu_q_uniq a hadj ha_notin_s

  have h_decomp :
      ∀ {x y : V} (w : G.Walk x y), 1 ≤ w.length →
        ∃ (v : V) (hadj : G.Adj x v) (tail : G.Walk v y), w = SimpleGraph.Walk.cons hadj tail := by
    intro x y w
    cases w with
    | nil => intro h; dsimp [SimpleGraph.Walk.length] at h; omega
    | cons hadj tail => intro _; exact ⟨_, hadj, tail, rfl⟩

  have h_rev_len : 1 ≤ w_ext.reverse.length := by
    rw [SimpleGraph.Walk.length_reverse]
    omega

  let w_rev := w_ext.reverse
  have hw_rev_path : w_rev.IsPath := hw_ext_path.reverse

  obtain ⟨v, hadj_qv, tail, hw_cons⟩ := h_decomp w_rev h_rev_len

  have h_first_edge : s(E.q, v) ∈ w_rev.edges := by
    rw [hw_cons, SimpleGraph.Walk.edges_cons]
    exact List.mem_cons_self ..

  have hv_in_supp : v ∈ w_ext.support := by
    have : v ∈ w_rev.support := by
      rw [hw_cons, SimpleGraph.Walk.support_cons]
      exact List.mem_cons_of_mem _ (SimpleGraph.Walk.start_mem_support tail)
    change v ∈ w_ext.reverse.support at this
    rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this

  have hv_notin_s : v ∉ E.s := by
    intro hv_s
    have hv_diff := hw_ext_supp v hv_in_supp
    refine hv_diff ⟨hv_s, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    refine ⟨?_, hadj_qv.ne.symm⟩
    intro heq
    subst heq
    -- v = E.p, so tail in w_rev goes from E.p to E.p.
    -- Path property forces tail to be nil.
    have h_tail_len_zero : tail.length = 0 := by
      have h_nodup : w_rev.support.Nodup := hw_rev_path.2
      rw [hw_cons, SimpleGraph.Walk.support_cons] at h_nodup
      cases tail with
      | nil => rfl
      | cons hadj_p_w rest =>
        exfalso
        rw [SimpleGraph.Walk.support_cons] at h_nodup
        have h_nodup_tail := (List.nodup_cons.mp h_nodup).2
        have hp_not_in_rest := (List.nodup_cons.mp h_nodup_tail).1
        have hp_in_rest : E.p ∈ rest.support := SimpleGraph.Walk.end_mem_support rest
        exact hp_not_in_rest hp_in_rest
    have h_len1 : w_rev.length = 1 := by
      rw [hw_cons]
      dsimp [SimpleGraph.Walk.length]
      omega
    have : w_ext.length = 1 := by
      change w_ext.reverse.length = 1 at h_len1
      rwa [SimpleGraph.Walk.length_reverse] at h_len1
    omega

  have hv_eq_uq : v = u_q := hu_q_uniq v hadj_qv hv_notin_s
  rw [ha_eq_uq, ← hv_eq_uq]
  change s(E.q, v) ∈ w_ext.reverse.edges at h_first_edge
  rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h_first_edge
  exact h_first_edge

/-- A chord on `w_ext` incident to an attachment port must already belong to `w_ext.edges`. -/
lemma TwoAttachmentGadget.port_incident_chord_in_wext_edges
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_len_ge2 : 2 ≤ w_ext.length)
    (a b : V) (ha_ext : a ∈ w_ext.support) (hb_ext : b ∈ w_ext.support)
    (hab : a ≠ b) (hadj : G.Adj a b)
    (h_not_pq : ¬ (a = E.p ∧ b = E.q ∨ a = E.q ∧ b = E.p))
    (h_port : a = E.p ∨ a = E.q ∨ b = E.p ∨ b = E.q) :
    s(a, b) ∈ w_ext.edges := by
  rcases h_port with rfl | rfl | rfl | rfl
  · -- a = E.p
    have hb_ne_q : b ≠ E.q := by
      intro hb_q
      exact h_not_pq (Or.inl ⟨rfl, hb_q⟩)
    have hb_notin_s : b ∉ E.s := by
      intro hb_s
      have hb_diff : b ∈ E.s \ {E.p, E.q} := by
        refine ⟨hb_s, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hab.symm, hb_ne_q⟩
      exact hw_ext_supp b hb_ext hb_diff
    exact TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 b hadj hb_notin_s

  · -- a = E.q
    have hb_ne_p : b ≠ E.p := by
      intro hb_p
      exact h_not_pq (Or.inr ⟨rfl, hb_p⟩)
    have hb_notin_s : b ∉ E.s := by
      intro hb_s
      have hb_diff : b ∈ E.s \ {E.p, E.q} := by
        refine ⟨hb_s, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hb_ne_p, hab.symm⟩
      exact hw_ext_supp b hb_ext hb_diff
    exact TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 b hadj hb_notin_s

  · -- b = E.p
    have ha_ne_q : a ≠ E.q := by
      intro ha_q
      exact h_not_pq (Or.inr ⟨ha_q, rfl⟩)
    have ha_notin_s : a ∉ E.s := by
      intro ha_s
      have ha_diff : a ∈ E.s \ {E.p, E.q} := by
        refine ⟨ha_s, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hab, ha_ne_q⟩
      exact hw_ext_supp a ha_ext ha_diff
    have h_edge := TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 a hadj.symm ha_notin_s
    rwa [Sym2.eq_swap]

  · -- b = E.q
    have ha_ne_p : a ≠ E.p := by
      intro ha_p
      exact h_not_pq (Or.inl ⟨ha_p, rfl⟩)
    have ha_notin_s : a ∉ E.s := by
      intro ha_s
      have ha_diff : a ∈ E.s \ {E.p, E.q} := by
        refine ⟨ha_s, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨ha_ne_p, hab⟩
      exact hw_ext_supp a ha_ext ha_diff
    have h_edge := TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 a hadj.symm ha_notin_s
    rwa [Sym2.eq_swap]


/-- Given the gadget and its forced external path of length `shift` (`2^k` or `2^k + 1`),
    the cubic topology of `E.s` forces an internal path whose spliced cycle length
    is a power of two. -/
lemma exists_internal_path_length_matching_ext1_ext1
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (h_nonempty_interior : (E.s \ {E.p, E.q}).Nonempty)
    (shift : ℕ) (h_shift : ∃ k : ℕ, 1 ≤ k ∧ (shift = 2 ^ k ∨ shift = 2 ^ k + 1))
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_chordless : ∀ a ∈ w_ext.support, ∀ b ∈ w_ext.support,
      a ∉ ({E.p, E.q} : Set V) → b ∉ ({E.p, E.q} : Set V) →
      a ≠ b → G.Adj a b → s(a, b) ∈ w_ext.edges)
    (hw_ext_len : w_ext.length = shift) :
    ∃ ℓ ∈ PathLengths G (TwoAttachmentGadget.toSubgraph E) E.p E.q, IsPowerOfTwo (ℓ + shift) := by
  classical

  -- Sub-Goal 1: Extract internal path w_int
  obtain ⟨w_int, hw_int_path, hw_int_supp⟩ :=
    TwoAttachmentGadget.exists_internal_path G E h_min

  obtain ⟨w_int', hw_int_path', hw_int_supp', hw_int_len_le, hw_int_chordless⟩ :=
    exists_chordless_path G w_int hw_int_path hw_int_supp

  -- Form the glued cycle C_glued from the EXACT same w_ext and w_int
  let C_glued := w_int'.append w_ext.reverse
  have hC_glued_cycle : C_glued.IsCycle := by
    refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path' hw_ext_path.reverse ?_ ?_
    · intro x hx_int hx_ext_rev
      have hx_int_supp : x ∈ w_int'.support := List.mem_of_mem_tail hx_int
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev
      have hx_ext_in_rev : x ∈ w_ext.support.reverse := List.mem_of_mem_tail hx_ext_rev
      have hx_ext_supp : x ∈ w_ext.support := by rwa [List.mem_reverse] at hx_ext_in_rev

      have hx_s : x ∈ E.s := hw_int_supp' x hx_int_supp
      have hx_not_int : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp
      have hx_pq : x = E.p ∨ x = E.q := by
        by_contra h_not_pq
        exact hx_not_int ⟨hx_s, h_not_pq⟩

      rcases hx_pq with rfl | rfl
      · have h_nodup := hw_int_path'.support_nodup
        rw [w_int'.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_int
      · have h_rev_path : w_ext.reverse.IsPath := hw_ext_path.reverse
        have h_nodup := h_rev_path.support_nodup
        rw [w_ext.reverse.support_eq_cons] at h_nodup
        rw [← SimpleGraph.Walk.support_reverse] at hx_ext_rev
        exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
    · rw [SimpleGraph.Walk.length_reverse]
      have h_int_pos : 1 ≤ w_int.length := by
        by_contra h_zero
        have : w_int.length = 0 := by omega
        have : E.p = E.q := SimpleGraph.Walk.eq_of_length_eq_zero this
        exact E.h_ne this
      have h_ext_ge_2 : 2 ≤ w_ext.length := by
        rw [hw_ext_len]
        obtain ⟨k, hk, rfl | rfl⟩ := h_shift
        · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      right
      omega

  have hC_len : C_glued.length = w_int'.length + shift := by
    dsimp [C_glued]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw_ext_len]

  -- If w_int itself gives a power of two, we are done
  by_cases h_pow : IsPowerOfTwo (w_int.length + shift)
  · refine ⟨w_int.length, ?_, h_pow⟩
    exact ⟨w_int, hw_int_path, hw_int_supp, rfl⟩

  · -- If base path does not match, branch on chords in C_glued
    by_cases h_chord : ∃ (a b : V), a ∈ C_glued.support ∧ b ∈ C_glued.support ∧ a ≠ b ∧
        G.Adj a b ∧ s(a, b) ∉ C_glued.edges
    · -- Sub-Goal 2: a chord exists somewhere in C_glued.
      obtain ⟨a, b, ha, hb, hab, hadj, hne_edge⟩ := h_chord

      -- C_glued.edges ⊇ w_int'.edges: needed below to rule out "both endpoints
      -- lie in w_int'" using chordlessness of w_int' itself.
      have h_wint_edges_sub : ∀ e, e ∈ w_int'.edges → e ∈ C_glued.edges := by
        intro e he
        simp only [C_glued, SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ he

      -- Because w_int' is chordless, a chord can't have both endpoints there.
      have h_not_both_int : ¬ (a ∈ w_int'.support ∧ b ∈ w_int'.support) := by
        rintro ⟨ha_int, hb_int⟩
        exact hne_edge (h_wint_edges_sub _ (hw_int_chordless a ha_int b hb_int hab hadj))

      -- Membership in C_glued.support splits along the append: every vertex is
      -- either in w_int'.support or in w_ext.reverse.support (= w_ext.support).
      have h_split : ∀ x ∈ C_glued.support, x ∈ w_int'.support ∨ x ∈ w_ext.support := by
        intro x hx
        simp only [C_glued, SimpleGraph.Walk.support_append] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Or.inl h
        · exact Or.inr (by
            have h_rev : x ∈ w_ext.reverse.support := List.mem_of_mem_tail h
            rw [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h_rev
            exact h_rev)
          -- ^ name/orientation of support_reverse vs mem_reverse worth
          --   double-checking against your Mathlib version

      rcases h_split a ha with ha_int | ha_ext
      · -- a ∈ w_int', so (by h_not_both_int) b ∉ w_int' — chord crosses the seam,
        -- with a on the internal side.
        have hb_ext : b ∈ w_ext.support := by
          rcases h_split b hb with hb_int | hb_ext
          · exact absurd ⟨ha_int, hb_int⟩ h_not_both_int
          · exact hb_ext
        -- crossing chord: a ∈ w_int'.support, b ∈ w_ext.support
        have ha_s : a ∈ E.s := hw_int_supp' a ha_int
        by_cases ha_pq : a = E.p ∨ a = E.q
        · -- Case 3 in the Guide: a ∈ {p, q}
          rcases ha_pq with rfl | rfl
          · -- a = E.p
            have hb_notin_s : b ∉ E.s := by
              intro hb_s
              by_cases hb_q : b = E.q
              · subst hb_q
                exact h_not_both_int ⟨SimpleGraph.Walk.start_mem_support w_int',
                                     SimpleGraph.Walk.end_mem_support w_int'⟩
              · have hb_in_diff : b ∈ E.s \ {E.p, E.q} := by
                  refine ⟨hb_s, ?_⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact ⟨hadj.ne.symm, hb_q⟩
                exact hw_ext_supp b hb_ext hb_in_diff

            have h_wext_ge2 : 2 ≤ w_ext.length := by
              rw [hw_ext_len]
              obtain ⟨k, hk, rfl | rfl⟩ := h_shift
              · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
                omega
              · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                omega

            have h_edge_in : s(E.p, b) ∈ w_ext.edges :=
              E.port_external_chord_in_wext_edges G h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 b hadj hb_notin_s

            exfalso
            apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact h_edge_in
          · -- a = E.q (completely symmetric via extQ_eq_one)
            have hb_notin_s : b ∉ E.s := by
              intro hb_s
              by_cases hb_p : b = E.p
              · subst hb_p
                exact h_not_both_int ⟨SimpleGraph.Walk.end_mem_support w_int',
                                     SimpleGraph.Walk.start_mem_support w_int'⟩
              · have hb_in_diff : b ∈ E.s \ {E.p, E.q} := by
                  refine ⟨hb_s, ?_⟩
                  simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                  exact ⟨hb_p, hadj.ne.symm⟩
                exact hw_ext_supp b hb_ext hb_in_diff
            have hQ1 : E.extQ G = 1 := TwoAttachmentGadget.extQ_eq_one G E h_min
            obtain ⟨u_q, hu_q_adj, hu_q_notin, hu_q_uniq⟩ :=
              E.exists_unique_ext_neighbor_q G hQ1
            have hb_eq_uq : b = u_q := hu_q_uniq b hadj hb_notin_s
            -- Symmetrically, the last edge of w_ext is incident to q and must be to u_q
            have h_wext_ge2 : 2 ≤ w_ext.length := by
              rw [hw_ext_len]
              obtain ⟨k, hk, rfl | rfl⟩ := h_shift
              · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
                omega
              · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                omega

            have h_edge_in : s(E.q, b) ∈ w_ext.edges :=
              TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 b hadj hb_notin_s

            exfalso
            apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            -- At this point, the goal is s(E.q, b) ∈ w_ext.edges (or s(b, E.q) ∈ w_ext.edges)
            -- Use `Sym2.eq_swap` directly on the term if needed:
            exact Sym2.eq_swap ▸ h_edge_in

        · -- Case 2 in the Guide: a ∉ {p, q}
          push Not at ha_pq
          obtain ⟨ha_ne_p, ha_ne_q⟩ := ha_pq
          -- Since a is in the interior, E.h_sealed forces all neighbors of a to be in E.s
          have hb_in_s : b ∈ E.s := E.h_sealed a ha_s ha_ne_p ha_ne_q b hadj
          -- Combined with hw_ext_supp, b must be in {p, q}
          have hb_not_diff := hw_ext_supp b hb_ext
          have hb_pq : b = E.p ∨ b = E.q := by
            by_contra hb_not_pq
            exact hb_not_diff ⟨hb_in_s, hb_not_pq⟩
          -- Take the subpath of w_int' between p and a, then attach the chord edge (a, b)
          -- This strictly shortens w_int' and recurses on path length.
          -- Combined with hw_ext_supp, b must be in {p, q}
          have hb_not_diff := hw_ext_supp b hb_ext
          have hb_pq : b = E.p ∨ b = E.q := by
            by_contra hb_not_pq
            exact hb_not_diff ⟨hb_in_s, hb_not_pq⟩
          -- But both E.p and E.q belong to w_int'.support!
          have hb_in_int : b ∈ w_int'.support := by
            rcases hb_pq with rfl | rfl
            · exact SimpleGraph.Walk.start_mem_support w_int'
            · exact SimpleGraph.Walk.end_mem_support w_int'
          exact False.elim (h_not_both_int ⟨ha_int, hb_in_int⟩)
      · rcases h_split b hb with hb_int | hb_ext
        · -- b ∈ w_int', a ∈ w_ext — crossing chord, symmetric to the case above
          have hb_s : b ∈ E.s := hw_int_supp' b hb_int
          by_cases hb_pq : b = E.p ∨ b = E.q
          · rcases hb_pq with rfl | rfl
            · -- b = E.p: external neighbor of p
              have ha_notin_s : a ∉ E.s := by
                intro ha_s
                by_cases ha_q : a = E.q
                · subst ha_q
                  exact h_not_both_int ⟨SimpleGraph.Walk.end_mem_support w_int',
                     SimpleGraph.Walk.start_mem_support w_int'⟩
                · have ha_in_diff : a ∈ E.s \ {E.p, E.q} := by
                    refine ⟨ha_s, ?_⟩
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                    exact ⟨hadj.ne, ha_q⟩
                  exact hw_ext_supp a ha_ext ha_in_diff

              have h_wext_ge2 : 2 ≤ w_ext.length := by
                rw [hw_ext_len]
                obtain ⟨k, hk, rfl | rfl⟩ := h_shift
                · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
                  omega
                · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  omega

              have h_edge_in : s(E.p, a) ∈ w_ext.edges :=
                TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 a hadj.symm ha_notin_s

              exfalso
              apply hne_edge
              simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
              right
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
              rw [Sym2.eq_swap]
              exact h_edge_in

            · -- b = E.q: external neighbor of q
              have ha_notin_s : a ∉ E.s := by
                intro ha_s
                by_cases ha_p : a = E.p
                · subst ha_p
                  exact h_not_both_int ⟨SimpleGraph.Walk.start_mem_support w_int',
                                       SimpleGraph.Walk.end_mem_support w_int'⟩
                · have ha_in_diff : a ∈ E.s \ {E.p, E.q} := by
                    refine ⟨ha_s, ?_⟩
                    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
                    exact ⟨ha_p, hadj.ne⟩
                  exact hw_ext_supp a ha_ext ha_in_diff

              have h_wext_ge2 : 2 ≤ w_ext.length := by
                rw [hw_ext_len]
                obtain ⟨k, hk, rfl | rfl⟩ := h_shift
                · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
                  omega
                · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
                  omega

              have h_edge_in : s(E.q, a) ∈ w_ext.edges :=
                TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 a hadj.symm ha_notin_s

              exfalso
              apply hne_edge
              simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
              right
              rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
              rw [Sym2.eq_swap]
              exact h_edge_in

          · -- Case b ∉ {p, q}: interior vertex sealed inside E.s
            push Not at hb_pq
            obtain ⟨hb_ne_p, hb_ne_q⟩ := hb_pq
            have ha_in_s : a ∈ E.s := E.h_sealed b hb_s hb_ne_p hb_ne_q a hadj.symm
            have ha_not_diff := hw_ext_supp a ha_ext
            have ha_pq : a = E.p ∨ a = E.q := by
              by_contra ha_not_pq
              exact ha_not_diff ⟨ha_in_s, ha_not_pq⟩
            have ha_in_int : a ∈ w_int'.support := by
              rcases ha_pq with rfl | rfl
              · exact SimpleGraph.Walk.start_mem_support w_int'
              · exact SimpleGraph.Walk.end_mem_support w_int'
            exact False.elim (h_not_both_int ⟨ha_in_int, hb_int⟩)
        · -- both a, b ∈ w_ext.support — chord lies entirely on the external path
          have h_wext_ge2 : 2 ≤ w_ext.length := by
            rw [hw_ext_len]
            obtain ⟨k, hk, rfl | rfl⟩ := h_shift
            · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
              omega
            · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
              omega

          have h_not_pq : ¬ (a = E.p ∧ b = E.q ∨ a = E.q ∧ b = E.p) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h_not_both_int ⟨SimpleGraph.Walk.start_mem_support w_int',
                                   SimpleGraph.Walk.end_mem_support w_int'⟩
            · exact h_not_both_int ⟨SimpleGraph.Walk.end_mem_support w_int',
                                   SimpleGraph.Walk.start_mem_support w_int'⟩

          by_cases h_port : a = E.p ∨ a = E.q ∨ b = E.p ∨ b = E.q
          · have h_edge_in : s(a, b) ∈ w_ext.edges :=
              TwoAttachmentGadget.port_incident_chord_in_wext_edges G E h_min w_ext
                hw_ext_path hw_ext_supp h_wext_ge2 a b ha_ext hb_ext hab hadj h_not_pq h_port
            exfalso
            apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact h_edge_in
          · -- Both a and b are strictly interior to w_ext
            push Not at h_port
            obtain ⟨ha_ne_p, ha_ne_q, hb_ne_p, hb_ne_q⟩ := h_port
            have ha_not_pq : a ∉ ({E.p, E.q} : Set V) := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨ha_ne_p, ha_ne_q⟩
            have hb_not_pq : b ∉ ({E.p, E.q} : Set V) := by
              simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
              exact ⟨hb_ne_p, hb_ne_q⟩
            have h_edge_in : s(a, b) ∈ w_ext.edges :=
              hw_ext_chordless a ha_ext b hb_ext ha_not_pq hb_not_pq hab hadj
            exfalso
            apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right
            rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact h_edge_in

    · -- Sub-Goal 3: no chords anywhere in C_glued, i.e. C_glued is an induced cycle.
      push Not at h_chord
      -- h_chord : ∀ a ∈ C_glued.support, ∀ b ∈ C_glued.support,
      --             a ≠ b → G.Adj a b → s(a, b) ∈ C_glued.edges
      --
      -- Combined with hw_int_chordless (already known, free from Step 1) this tells
      -- you every G-neighbor of every interior vertex either lies along C_glued or
      -- is one of the (at most) two "gadget-external" spare edges per vertex.
      -- The cubic-saturation argument needs to turn that spare-edge accounting
      -- into an alternate path w_alt with the length you need.
      sorry -- HARD sor_ry: cubic-saturation / alternate-path construction

/-- A non-trivial two-attachment gadget cannot exist inside a minimal
    counterexample to the Erdős–Gyárfás conjecture — *conditional on*
    `exists_internal_path_length_matching_ext1_ext1` above, the one
    genuinely open mathematical step.-/
theorem two_attachment_gadget_impossible
    (G : SimpleGraph V) [∀ v, Fintype (G.neighborSet v)]
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    (h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty) :
    False := by
  have hP1 : E.extP G = 1 := TwoAttachmentGadget.extP_eq_one G E h_min
  have hQ1 : E.extQ G = 1 := TwoAttachmentGadget.extQ_eq_one G E h_min

  -- 1. Extract the unique forced external path
  obtain ⟨shift, ⟨k, hk, hshift⟩, w_ext, hw_ext_path, hw_ext_supp, hw_ext_chordless, hw_ext_len⟩ :=
    TwoAttachmentGadget.exists_external_path_of_forced_cycle_ext1_ext1
      G E h_min hP1 hQ1 h_int_nonempty

  -- 2. Match the length using the aligned lemma on w_ext
  obtain ⟨ℓ, ⟨w_int, hw_int_path, hw_int_supp, rfl⟩, h_pow⟩ :=
    exists_internal_path_length_matching_ext1_ext1
      G E h_min h_int_nonempty shift ⟨k, hk, hshift⟩ w_ext hw_ext_path hw_ext_supp hw_ext_chordless hw_ext_len

  -- 3. Form the spliced simple cycle C in G
  let C := w_int.append w_ext.reverse
  have hC_cycle : C.IsCycle := by
    refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path hw_ext_path.reverse ?_ ?_
    · intro x hx_int hx_ext_rev
      have hx_int_supp : x ∈ w_int.support := List.mem_of_mem_tail hx_int
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev
      have hx_ext_in_rev : x ∈ w_ext.support.reverse := List.mem_of_mem_tail hx_ext_rev
      have hx_ext_supp : x ∈ w_ext.support := by rwa [List.mem_reverse] at hx_ext_in_rev
      have hx_s : x ∈ E.s := hw_int_supp x hx_int_supp
      have hx_notin : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp
      have hx_pq : x = E.p ∨ x = E.q := by
        by_contra h_not_pq
        exact hx_notin ⟨hx_s, h_not_pq⟩
      rcases hx_pq with rfl | rfl
      · have h_nodup := hw_int_path.support_nodup
        rw [w_int.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_int
      · have h_rev_path : w_ext.reverse.IsPath := hw_ext_path.reverse
        have h_nodup := h_rev_path.support_nodup
        rw [w_ext.reverse.support_eq_cons] at h_nodup
        rw [← SimpleGraph.Walk.support_reverse] at hx_ext_rev
        exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
    · rw [SimpleGraph.Walk.length_reverse]
      have h_ext_ge_2 : 2 ≤ w_ext.length := by
        rw [hw_ext_len]
        rcases hshift with rfl | rfl
        · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk
          omega
        · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow
          omega
      right
      omega

  have hC_len : C.length = w_int.length + shift := by
    dsimp [C]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw_ext_len]

  -- 4. Contradiction: G contains a dyadic cycle C
  have h_in_cycle_lengths : C.length ∈ cycle_lengths G :=
    ⟨E.p, C, hC_cycle, rfl⟩
  have h_avoids := h_min.1.2.1 C.length h_in_cycle_lengths
  rw [hC_len] at h_avoids
  exact h_avoids h_pow



/-- A minimal counterexample to Erdős–Gyárfás has no cut vertices. -/
theorem minimal_ce_no_cut_vertex {V : Type u} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V)
    (h_min : IsCubicMinimalCounterExample G) :
    ∀ (v : V), (G.induce {v}ᶜ).Preconnected := by
  classical
  intro v0
  by_contra h_preconn
  dsimp [SimpleGraph.Preconnected] at h_preconn
  push Not at h_preconn
  obtain ⟨⟨x, hx_ne⟩, ⟨y, hy_ne⟩, h_not_reach⟩ := h_preconn
  have h_cubic : DegreeThree G := h_min.2

  -- Component of x in G - v0
  let C_v : Set V :=
    {w | ∃ (hw : w ≠ v0), (G.induce ({v0}ᶜ : Set V)).Reachable ⟨x, hx_ne⟩ ⟨w, hw⟩}
  have hx_in_Cv : x ∈ C_v := ⟨hx_ne, SimpleGraph.Reachable.refl _⟩
  have hy_not_Cv : y ∉ C_v := by
    rintro ⟨_, h_reach⟩; exact h_not_reach h_reach
  have h_proper_Cv : C_v ≠ Set.univ := fun h => hy_not_Cv (h ▸ Set.mem_univ y)
  have h_sealed_Cv : ∀ w ∈ C_v, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C_v := by
    intro w ⟨hw_ne, hw_reach⟩ z hadj hz_ne
    have hadj_sub : (G.induce ({v0}ᶜ : Set V)).Adj ⟨w, hw_ne⟩ ⟨z, hz_ne⟩ := hadj
    exact ⟨hz_ne, hw_reach.trans hadj_sub.reachable⟩
  have hv0_notin_Cv : v0 ∉ C_v := fun ⟨hne, _⟩ => hne rfl

  have : DecidablePred (· ∈ C_v) := Classical.decPred _
  have : Fintype C_v := Subtype.fintype _
  have (u : C_v) : Fintype ((SimpleGraph.induce C_v G).neighborSet u) := Subtype.fintype _

  obtain ⟨⟨w, hw_Cv⟩, hw_deg_le_2⟩ :=
    minimal_ce_proper_induced_low_degree G h_min C_v h_proper_Cv

  have hw_v_adj : G.Adj w v0 := by
    by_contra h_not_adj
    have h_all_in : ∀ z : V, G.Adj w z → z ∈ C_v := fun z hadj =>
      h_sealed_Cv w hw_Cv z hadj (fun hz => by subst hz; exact h_not_adj hadj)
    have h_card_eq : Fintype.card ((SimpleGraph.induce C_v G).neighborSet ⟨w, hw_Cv⟩) =
        Fintype.card (G.neighborSet w) := by
      apply Fintype.card_congr
      exact { toFun := fun a => ⟨a.1.1, a.2⟩
              invFun := fun a => ⟨⟨a.1, h_all_in a.1 a.2⟩, a.2⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
    have h_card_G : Fintype.card (G.neighborSet w) = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact h_min.2 w
    have hw_deg_le_2' : Fintype.card ((SimpleGraph.induce C_v G).neighborSet ⟨w, hw_Cv⟩) ≤ 2 := by
      have h_inst : (inferInstance : Fintype ((SimpleGraph.induce C_v G).neighborSet ⟨w, hw_Cv⟩)) =
          this ⟨w, hw_Cv⟩ :=
        Subsingleton.elim _ _
      rw [SimpleGraph.card_neighborSet_eq_degree]
      convert hw_deg_le_2
    omega

  -- Component of y in G - v0
  let D_v : Set V :=
    {w | ∃ (hw : w ≠ v0), (G.induce ({v0}ᶜ : Set V)).Reachable ⟨y, hy_ne⟩ ⟨w, hw⟩}
  have hy_in_Dv : y ∈ D_v := ⟨hy_ne, SimpleGraph.Reachable.refl _⟩
  have h_disj : ∀ z, z ∈ C_v → z ∈ D_v → False := by
    rintro z ⟨_, hzC⟩ ⟨_, hzD⟩
    exact h_not_reach (hzC.trans hzD.symm)
  have hx_not_Dv : x ∉ D_v := fun hx => h_disj x hx_in_Cv hx
  have h_proper_Dv : D_v ≠ Set.univ := fun h => hx_not_Dv (h ▸ Set.mem_univ x)
  have h_sealed_Dv : ∀ w ∈ D_v, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ D_v := by
    intro w ⟨hw_ne, hw_reach⟩ z hadj hz_ne
    have hadj_sub : (G.induce ({v0}ᶜ : Set V)).Adj ⟨w, hw_ne⟩ ⟨z, hz_ne⟩ := hadj
    exact ⟨hz_ne, hw_reach.trans hadj_sub.reachable⟩
  have hv0_notin_Dv : v0 ∉ D_v := fun ⟨hne, _⟩ => hne rfl

  have : DecidablePred (· ∈ D_v) := Classical.decPred _
  have : Fintype D_v := Subtype.fintype _
  have inst_D (u : D_v) : Fintype ((SimpleGraph.induce D_v G).neighborSet u) := Subtype.fintype _

  obtain ⟨⟨w', hw'_Dv⟩, hw'_deg_le_2⟩ :=
    minimal_ce_proper_induced_low_degree G h_min D_v h_proper_Dv

  have hw'_v_adj : G.Adj w' v0 := by
    by_contra h_not_adj
    have h_all_in : ∀ z : V, G.Adj w' z → z ∈ D_v := fun z hadj =>
      h_sealed_Dv w' hw'_Dv z hadj (fun hz => by subst hz; exact h_not_adj hadj)
    have h_card_eq : Fintype.card ((SimpleGraph.induce D_v G).neighborSet ⟨w', hw'_Dv⟩) =
        Fintype.card (G.neighborSet w') := by
      apply Fintype.card_congr
      exact { toFun := fun a => ⟨a.1.1, a.2⟩
              invFun := fun a => ⟨⟨a.1, h_all_in a.1 a.2⟩, a.2⟩
              left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
              right_inv := fun _ => Subtype.ext rfl }
    have h_card_G : Fintype.card (G.neighborSet w') = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact h_min.2 w'
    have hw'_deg_le_2' : Fintype.card ((SimpleGraph.induce D_v G).neighborSet ⟨w', hw'_Dv⟩) ≤ 2 := by
      have h_inst : (inferInstance : Fintype ((SimpleGraph.induce D_v G).neighborSet ⟨w', hw'_Dv⟩)) =
          inst_D ⟨w', hw'_Dv⟩ :=
        Subsingleton.elim _ _
      rw [SimpleGraph.card_neighborSet_eq_degree]
      convert hw'_deg_le_2
    omega

  have e_sum :
      Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} +
      Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} ≤
      Fintype.card (G.neighborSet v0) := by
    let f : {a : G.neighborSet v0 // (a : V) ∈ C_v} ⊕
            {a : G.neighborSet v0 // (a : V) ∈ D_v} → G.neighborSet v0 :=
      fun x => match x with
      | Sum.inl ⟨a, _⟩ => a
      | Sum.inr ⟨b, _⟩ => b
    have h_inj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b
      · rename_i a1 b1
        apply congrArg Sum.inl
        exact Subtype.ext hab
      · rename_i a1 b1
        exfalso
        have h_eq : (a1.1.1 : V) = (b1.1.1 : V) := congrArg Subtype.val hab
        have ha_C : (a1.1.1 : V) ∈ C_v := a1.property
        have hb_D : (b1.1.1 : V) ∈ D_v := b1.property
        rw [h_eq] at ha_C
        exact h_disj _ ha_C hb_D
      · rename_i a1 b1
        exfalso
        have h_eq : (a1.1.1 : V) = (b1.1.1 : V) := congrArg Subtype.val hab
        have ha_D : (a1.1.1 : V) ∈ D_v := a1.property
        have hb_C : (b1.1.1 : V) ∈ C_v := b1.property
        rw [h_eq] at ha_D
        exact h_disj _ hb_C ha_D
      · rename_i a1 b1
        apply congrArg Sum.inr
        exact Subtype.ext hab
    rw [← Fintype.card_sum]
    exact Fintype.card_le_of_injective f h_inj

  have hn_C_pos : 0 < Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_v_adj.symm⟩, hw_Cv⟩⟩
  have hn_D_pos : 0 < Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} :=
    Fintype.card_pos_iff.mpr ⟨⟨⟨w', hw'_v_adj.symm⟩, hw'_Dv⟩⟩

  have h_disj_cards : Fintype.card C_v + Fintype.card D_v < Fintype.card V := by
    let f : C_v ⊕ D_v → V := fun x => match x with
      | Sum.inl c => c.1
      | Sum.inr d => d.1
    have h_inj : Function.Injective f := by
      intro a b hab
      cases a <;> cases b
      · rename_i a1 b1
        dsimp [f] at hab
        exact congrArg Sum.inl (Subtype.ext hab)
      · rename_i a1 b1
        dsimp [f] at hab
        exfalso
        exact h_disj a1.1 a1.2 (hab ▸ b1.2)
      · rename_i a1 b1
        dsimp [f] at hab
        exfalso
        have h_in_D : (b1.1 : V) ∈ D_v := hab ▸ a1.2
        exact h_disj b1.1 b1.2 h_in_D
      · rename_i a1 b1
        dsimp [f] at hab
        exact congrArg Sum.inr (Subtype.ext hab)
    have h_not_surj : ¬ Function.Surjective f := by
      intro h_surj
      obtain ⟨z, hz⟩ := h_surj v0
      cases z with
      | inl c =>
        dsimp [f] at hz
        exact hv0_notin_Cv (hz ▸ c.2)
      | inr d =>
        dsimp [f] at hz
        exact hv0_notin_Dv (hz ▸ d.2)
    have h_lt := Fintype.card_lt_of_injective_not_surjective f h_inj h_not_surj
    rw [Fintype.card_sum] at h_lt
    exact h_lt

  have h_smaller_exists : 2 * Fintype.card C_v < Fintype.card V ∨ 2 * Fintype.card D_v < Fintype.card V := by
    by_cases hC : 2 * Fintype.card C_v < Fintype.card V
    · exact Or.inl hC
    · apply Or.inr
      have h_not : Fintype.card V ≤ 2 * Fintype.card C_v := by omega
      have h_sum : 2 * (Fintype.card C_v + Fintype.card D_v) < 2 * Fintype.card V := by
        exact Nat.mul_lt_mul_of_pos_left h_disj_cards (by decide)
      rw [Nat.mul_add] at h_sum
      -- Now: 2 * C_v + 2 * D_v < 2 * V and V ≤ 2 * C_v
      -- Hence: V + 2 * D_v ≤ 2 * C_v + 2 * D_v < 2 * V
      -- So: 2 * D_v < V
      omega

  have build_pendant :
      ∀ (C : Set V) [instC : Fintype C] [instH : ∀ u : C, Fintype ((G.induce C).neighborSet u)],
        C ≠ Set.univ → v0 ∉ C →
        (∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C) →
        ∀ (w : V) (hw_C : w ∈ C), G.Adj w v0 →
        Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C} = 1 →
        2 * Fintype.card C < Fintype.card V →
        False := by
    intro C instC instH h_proper hv0_notin h_sealed w hw_C hadj hn1 h_card_le
    have h_unique : ∀ a : V, G.Adj v0 a → a ∈ C → a = w := by
      intro a ha_adj ha_C
      have h_card1 := Fintype.card_eq_one_iff.mp hn1
      obtain ⟨⟨⟨e0, he0_adj⟩, he0_C⟩, he0_uniq⟩ := h_card1
      have h1 := he0_uniq ⟨⟨a, ha_adj⟩, ha_C⟩
      have h2 := he0_uniq ⟨⟨w, hadj.symm⟩, hw_C⟩
      exact (congrArg (Subtype.val ∘ Subtype.val) h1).trans
        (congrArg (Subtype.val ∘ Subtype.val) h2).symm
    have h_deg_rest : ∀ z : C, (z : V) ≠ w → (G.induce C).degree z = 3 := by
      intro ⟨z, hz_C⟩ hz_ne
      have hz_not_v0 : ¬ G.Adj z v0 := fun h => hz_ne (h_unique z h.symm hz_C)
      have h_all_in : ∀ a : V, G.Adj z a → a ∈ C := fun a ha =>
        h_sealed z hz_C a ha (fun heq => by subst heq; exact hz_not_v0 ha)
      have h_deg_eq : (G.induce C).degree (⟨z, hz_C⟩ : C) = G.degree z := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        apply Fintype.card_congr
        exact { toFun := fun a => ⟨a.1.1, a.2⟩
                invFun := fun a => ⟨⟨a.1, h_all_in a.1 a.2⟩, a.2⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ => Subtype.ext rfl }
      rw [h_deg_eq]; exact h_cubic z
    have h_deg_w2 : (G.induce C).degree (⟨w, hw_C⟩ : C) = 2 := by
      have e_split :
          {a : G.neighborSet w // (a : V) = v0} ⊕
          {a : G.neighborSet w // (a : V) ≠ v0} ≃ G.neighborSet w :=
        Equiv.sumCompl (fun (a : G.neighborSet w) => (a : V) = v0)
      have h_left : Fintype.card {a : G.neighborSet w // (a : V) = v0} = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨v0, hadj⟩, rfl⟩, ?_⟩
        rintro ⟨⟨a, ha⟩, rfl⟩
        rfl
      have e_right :
          {a : G.neighborSet w // (a : V) ≠ v0} ≃ (G.induce C).neighborSet ⟨w, hw_C⟩ := {
        toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
          ⟨⟨a, h_sealed w hw_C a ha_adj (fun hc => ha_ne hc)⟩, ha_adj⟩
        invFun := fun ⟨⟨a, ha_C⟩, ha_adj⟩ =>
          ⟨⟨a, ha_adj⟩, fun hc => hv0_notin (hc ▸ ha_C)⟩
        left_inv := by intro _; ext; rfl
        right_inv := by intro _; ext; rfl
      }
      have h_card_G : Fintype.card (G.neighborSet w) = 3 := by
        rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic w]
      have h_sum := Fintype.card_congr e_split
      rw [Fintype.card_sum, h_left, Fintype.card_congr e_right] at h_sum
      rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
      omega

    exact @pendant_component_impossible V _ _ G h_min C instC
      h_proper v0 w hw_C hv0_notin hadj
      (fun a ha z hz hz_notin => by
        by_contra hne
        exact hz_notin (h_sealed a ha z hz hne))
      (by
        convert h_deg_w2 using 1
        congr 1
        exact Subsingleton.elim _ _)
      (by
        intro z hz
        convert h_deg_rest z hz using 1
        congr 1
        exact Subsingleton.elim _ _)
      h_card_le

  have hn_deg3 : Fintype.card (G.neighborSet v0) = 3 := by
    rw [SimpleGraph.card_neighborSet_eq_degree]
    exact h_min.2 v0

  have hn_sum : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} +
                Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} ≤ 3 := by
    have h_same : Fintype.card (G.neighborSet v0) = Fintype.card ↑(G.neighborSet v0) :=
      fintype_card_eq _ _
    rw [← h_same, hn_deg3] at e_sum
    exact e_sum

  have hn_C_ge1 : 1 ≤ Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} := hn_C_pos
  have hn_D_ge1 : 1 ≤ Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} := hn_D_pos

  -- Parity lemma: Euler's handshake sum in G[C]
  have h_handshake_odd (C : Set V) [instC : Fintype C]
      (hv0_notin : v0 ∉ C)
      (h_sealed : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C)
      (p_v : V) (hp_in : p_v ∈ C) (hp_adj : G.Adj p_v v0)
      (hn1 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C} = 1) :
      Fintype.card C % 2 = 1 := by
    let p_C : C := ⟨p_v, hp_in⟩
    have h_C_pos : 1 ≤ Fintype.card C := Fintype.card_pos_iff.mpr ⟨p_C⟩
    let H := G.induce C
    have h_split : ∑ v : C, H.degree v = H.degree p_C + ∑ v ∈ Finset.univ.erase p_C, H.degree v := by
      rw [← Finset.add_sum_erase _ _ (Finset.mem_univ p_C)]
    have h_unique : ∀ a : V, G.Adj v0 a → a ∈ C → a = p_v := by
      intro a ha_adj ha_C
      have h_card1 := Fintype.card_eq_one_iff.mp hn1
      obtain ⟨⟨⟨e0, he0_adj⟩, he0_C⟩, he0_uniq⟩ := h_card1
      have h1 := he0_uniq ⟨⟨a, ha_adj⟩, ha_C⟩
      have h2 := he0_uniq ⟨⟨p_v, hp_adj.symm⟩, hp_in⟩
      exact (congrArg (Subtype.val ∘ Subtype.val) h1).trans
        (congrArg (Subtype.val ∘ Subtype.val) h2).symm
    have h_deg_rest : ∀ z : C, (z : V) ≠ p_v → H.degree z = 3 := by
      intro ⟨z, hz_C⟩ hz_ne
      have hz_not_v0 : ¬ G.Adj z v0 := fun h => hz_ne (h_unique z h.symm hz_C)
      have h_all_in : ∀ a : V, G.Adj z a → a ∈ C := fun a ha =>
        h_sealed z hz_C a ha (fun heq => by subst heq; exact hz_not_v0 ha)
      have h_deg_eq : H.degree (⟨z, hz_C⟩ : C) = G.degree z := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        apply Fintype.card_congr
        exact { toFun := fun a => ⟨a.1.1, a.2⟩
                invFun := fun a => ⟨⟨a.1, h_all_in a.1 a.2⟩, a.2⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ => Subtype.ext rfl }
      rw [h_deg_eq]; exact h_cubic z
    have h_deg_p2 : H.degree p_C = 2 := by
      have e_split :
          {a : G.neighborSet p_v // (a : V) = v0} ⊕
          {a : G.neighborSet p_v // (a : V) ≠ v0} ≃ G.neighborSet p_v :=
        Equiv.sumCompl (fun (a : G.neighborSet p_v) => (a : V) = v0)
      have h_left : Fintype.card {a : G.neighborSet p_v // (a : V) = v0} = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨v0, hp_adj⟩, rfl⟩, ?_⟩
        rintro ⟨⟨a, ha⟩, rfl⟩; rfl
      have e_right :
          {a : G.neighborSet p_v // (a : V) ≠ v0} ≃ H.neighborSet p_C := {
        toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
          ⟨⟨a, h_sealed p_v hp_in a ha_adj (fun hc => ha_ne hc)⟩, ha_adj⟩
        invFun := fun ⟨⟨a, ha_C⟩, ha_adj⟩ =>
          ⟨⟨a, ha_adj⟩, fun hc => hv0_notin (hc ▸ ha_C)⟩
        left_inv := by intro _; ext; rfl
        right_inv := by intro _; ext; rfl
      }
      have h_card_G : Fintype.card (G.neighborSet p_v) = 3 := by
        rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic p_v]
      have h_sum := Fintype.card_congr e_split
      rw [Fintype.card_sum, h_left, Fintype.card_congr e_right] at h_sum
      rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
      omega
    rw [h_deg_p2] at h_split
    have h_rest_sum : ∑ v ∈ Finset.univ.erase p_C, H.degree v = 3 * (Fintype.card C - 1) := by
      have h_const : ∀ v ∈ Finset.univ.erase p_C, H.degree v = 3 := by
        intro v hv
        have hne : (v : V) ≠ p_v := by
          intro heq
          have : v = p_C := Subtype.ext heq
          exact (Finset.mem_erase.mp hv).1 this
        exact h_deg_rest v hne
      rw [Finset.sum_congr rfl h_const, Finset.sum_const, nsmul_eq_mul]
      rw [Finset.card_erase_of_mem (Finset.mem_univ p_C), Finset.card_univ, mul_comm]
      congr 1
    rw [h_rest_sum] at h_split
    have h_handshake : ∑ v : C, H.degree v = 2 * H.edgeFinset.card :=
      H.sum_degrees_eq_twice_card_edges
    omega

  have build_gadget_two :
    ∀ (C : Set V) [instC : Fintype C] [instH : ∀ u : C, Fintype ((G.induce C).neighborSet u)],
      C ≠ Set.univ → v0 ∉ C →
      (∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C) →
      Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C} = 2 →
      2 * Fintype.card C ≤ Fintype.card V +2 →
      False := by
    intro C instC instH h_proper hv0_notin h_sealed hn2 h_size
    have h_lt : 1 < Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C} := by omega
    obtain ⟨⟨⟨n1, hn1_adj⟩, hn1_C⟩, ⟨⟨n2, hn2_adj⟩, hn2_C⟩, hn12_ne⟩ :=
      Fintype.one_lt_card_iff.mp h_lt
    have hn1_ne_n2 : n1 ≠ n2 := fun h => hn12_ne (by subst h; rfl)

    -- Every v0-neighbor in C has induced-degree exactly 2 (reused for both n1 and n2).
    have h_deg2 : ∀ (x : V) (hx_C : x ∈ C), G.Adj x v0 →
        (G.induce C).degree (⟨x, hx_C⟩ : C) = 2 := by
      intro x hx_C hx_adj
      have e_split :
          {a : G.neighborSet x // (a : V) = v0} ⊕
          {a : G.neighborSet x // (a : V) ≠ v0} ≃ G.neighborSet x :=
        Equiv.sumCompl (fun (a : G.neighborSet x) => (a : V) = v0)
      have h_left : Fintype.card {a : G.neighborSet x // (a : V) = v0} = 1 := by
        apply Fintype.card_eq_one_iff.mpr
        refine ⟨⟨⟨v0, hx_adj⟩, rfl⟩, ?_⟩
        rintro ⟨⟨a, ha⟩, rfl⟩; rfl
      have e_right :
          {a : G.neighborSet x // (a : V) ≠ v0} ≃ (G.induce C).neighborSet ⟨x, hx_C⟩ := {
        toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
          ⟨⟨a, h_sealed x hx_C a ha_adj ha_ne⟩, ha_adj⟩
        invFun := fun ⟨⟨a, ha_C⟩, ha_adj⟩ =>
          ⟨⟨a, ha_adj⟩, fun hc => hv0_notin (hc ▸ ha_C)⟩
        left_inv := by intro _; ext; rfl
        right_inv := by intro _; ext; rfl
      }
      have h_card_G : Fintype.card (G.neighborSet x) = 3 := by
        rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic x]
      have h_sum := Fintype.card_congr e_split
      rw [Fintype.card_sum, h_left, Fintype.card_congr e_right] at h_sum
      rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
      omega

    have h_unique : ∀ a : V, G.Adj v0 a → a ∈ C → a = n1 ∨ a = n2 := by
      intro a ha_adj ha_C
      have ha_mem_nbr : a ∈ G.neighborSet v0 := (SimpleGraph.mem_neighborSet G v0 a).mpr ha_adj
      let elem_a : {a : G.neighborSet v0 // (a : V) ∈ C} := ⟨⟨a, ha_mem_nbr⟩, ha_C⟩
      let elem_1 : {a : G.neighborSet v0 // (a : V) ∈ C} := ⟨⟨n1, hn1_adj⟩, hn1_C⟩
      let elem_2 : {a : G.neighborSet v0 // (a : V) ∈ C} := ⟨⟨n2, hn2_adj⟩, hn2_C⟩
      by_contra! h_ne
      have h_ne1 : elem_a ≠ elem_1 := fun h => h_ne.1 (congrArg (Subtype.val ∘ Subtype.val) h)
      have h_ne2 : elem_a ≠ elem_2 := fun h => h_ne.2 (congrArg (Subtype.val ∘ Subtype.val) h)
      have h_card_3 : ({elem_a, elem_1, elem_2} : Finset {a : G.neighborSet v0 // (a : V) ∈ C}).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_pair hn12_ne]
        · simp only [Finset.mem_insert, Finset.mem_singleton, not_or]
          exact ⟨h_ne1, h_ne2⟩
      have h_le := Finset.card_le_univ ({elem_a, elem_1, elem_2} : Finset {a : G.neighborSet v0 // (a : V) ∈ C})
      rw [h_card_3, hn2] at h_le
      omega

    have h_deg_rest : ∀ z : C, (z : V) ≠ n1 → (z : V) ≠ n2 → (G.induce C).degree z = 3 := by
      intro ⟨z, hz_C⟩ hz_n1 hz_n2
      have hz_not_v0 : ¬ G.Adj z v0 := fun h =>
        (h_unique z h.symm hz_C).elim hz_n1 hz_n2
      have h_all_in : ∀ a : V, G.Adj z a → a ∈ C := fun a ha =>
        h_sealed z hz_C a ha (fun heq => by subst heq; exact hz_not_v0 ha)
      have h_deg_eq : (G.induce C).degree (⟨z, hz_C⟩ : C) = G.degree z := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        apply Fintype.card_congr
        exact { toFun := fun a => ⟨a.1.1, a.2⟩
                invFun := fun a => ⟨⟨a.1, h_all_in a.1 a.2⟩, a.2⟩
                left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
                right_inv := fun _ => Subtype.ext rfl }
      rw [h_deg_eq]; exact h_cubic z

    have h_sealed_gadget : ∀ v ∈ C, v ≠ n1 → v ≠ n2 → ∀ w, G.Adj v w → w ∈ C := by
      intro v hv_C hv_n1 hv_n2 w hw_adj
      apply h_sealed v hv_C w hw_adj
      intro hw_v0
      exact (h_unique v (hw_v0 ▸ hw_adj).symm hv_C).elim hv_n1 hv_n2

    -- Nonempty interior: n1 has 2 distinct C-neighbors, so one of them is ≠ n2.
    have h_interior : (C \ {n1, n2}).Nonempty := by
      have h_deg : (G.induce C).degree ⟨n1, hn1_C⟩ = 2 := h_deg2 n1 hn1_C hn1_adj.symm
      have h_card : ((G.induce C).neighborFinset ⟨n1, hn1_C⟩).card = 2 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, h_deg]
      have h_one_lt : 1 < ((G.induce C).neighborFinset ⟨n1, hn1_C⟩).card := by
        rw [h_card]
        decide
      obtain ⟨⟨u, hu_C⟩, ⟨w, hw_C⟩, hu_mem, hw_mem, huw_ne⟩ :=
        Finset.one_lt_card_iff.mp h_one_lt
      have hu_adj : (G.induce C).Adj ⟨n1, hn1_C⟩ ⟨u, hu_C⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hu_mem
      have hw_adj : (G.induce C).Adj ⟨n1, hn1_C⟩ ⟨w, hw_C⟩ :=
        (SimpleGraph.mem_neighborFinset _ _ _).mp hw_mem
      have hu_ne_n1 : u ≠ n1 := fun h => (G.induce C).loopless.irrefl ⟨n1, hn1_C⟩ (h ▸ hu_adj)
      have hw_ne_n1 : w ≠ n1 := fun h => (G.induce C).loopless.irrefl ⟨n1, hn1_C⟩ (h ▸ hw_adj)
      have huw_val_ne : u ≠ w := fun h => huw_ne (Subtype.ext h)
      by_cases hu_eq_n2 : u = n2
      · refine ⟨w, hw_C, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hw_ne_n1, fun h => huw_val_ne (hu_eq_n2.trans h.symm)⟩
      · refine ⟨u, hu_C, ?_⟩
        simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
        exact ⟨hu_ne_n1, hu_eq_n2⟩

    have h_card_le : Fintype.card ↥C ≤ Fintype.card C := by
      exact le_rfl

    let E : TwoAttachmentGadget G :=
      { s := C, p := n1, q := n2
        hp_mem := hn1_C, hq_mem := hn2_C, h_ne := hn1_ne_n2, h_proper := h_proper
        h_deg_p := by convert (h_deg2 n1 hn1_C hn1_adj.symm)
        h_deg_q := by convert (h_deg2 n2 hn2_C hn2_adj.symm)
        h_deg_rest := by
          intro v hv_n1 hv_n2
          convert (h_deg_rest v hv_n1 hv_n2)
        h_sealed := h_sealed_gadget
        h_size := by convert h_size
         }
    exact two_attachment_gadget_impossible G h_min E h_interior

  have h_size_C_of_not_D : ¬ (2 * Fintype.card D_v < Fintype.card V) → 2 * Fintype.card C_v ≤ Fintype.card V := by
    intro h_not
    have : Fintype.card V ≤ 2 * Fintype.card D_v := by omega
    have h_sum := h_disj_cards
    omega

  have h_size_D_of_not_C : ¬ (2 * Fintype.card C_v < Fintype.card V) → 2 * Fintype.card D_v ≤ Fintype.card V := by
    intro h_not
    have : Fintype.card V ≤ 2 * Fintype.card C_v := by omega
    have h_sum := h_disj_cards
    omega

  rcases h_smaller_exists with h_small_C | h_small_D
  · by_cases hn_C1 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} = 1
    · have hn_C1' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v}
          (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 1 := by
        rw [← fintype_card_eq inferInstance _]
        exact hn_C1
      exact build_pendant C_v h_proper_Cv hv0_notin_Cv h_sealed_Cv w hw_Cv hw_v_adj hn_C1' h_small_C
    · have hn_D1 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} = 1 := by omega
      have hn_D1' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v}
          (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 1 := by
        rw [← fintype_card_eq inferInstance _]
        exact hn_D1
      by_cases h_small_D' : 2 * Fintype.card D_v < Fintype.card V
      · exact build_pendant D_v h_proper_Dv hv0_notin_Dv h_sealed_Dv w' hw'_Dv hw'_v_adj hn_D1' h_small_D'
      · have hn_C2 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} = 2 := by omega
        have hn_C2' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v}
            (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 2 := by
          rw [← fintype_card_eq inferInstance _]
          exact hn_C2
        exact build_gadget_two C_v h_proper_Cv hv0_notin_Cv h_sealed_Cv hn_C2' (by
          have h := h_size_C_of_not_D h_small_D'
          omega)

  · by_cases hn_D1 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} = 1
    · have hn_D1' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v}
          (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 1 := by
        rw [← fintype_card_eq inferInstance _]
        exact hn_D1
      exact build_pendant D_v h_proper_Dv hv0_notin_Dv h_sealed_Dv w' hw'_Dv hw'_v_adj hn_D1' h_small_D
    · have hn_C1 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} = 1 := by omega
      have hn_C1' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v}
          (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 1 := by
        rw [← fintype_card_eq inferInstance _]
        exact hn_C1
      by_cases h_small_C' : 2 * Fintype.card C_v < Fintype.card V
      · exact build_pendant C_v h_proper_Cv hv0_notin_Cv h_sealed_Cv w hw_Cv hw_v_adj hn_C1' h_small_C'
      · have hn_D2 : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} = 2 := by omega
        have hn_D2' : @Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v}
            (@Subtype.fintype _ _ (fun a => Classical.propDecidable _) _) = 2 := by
          rw [← fintype_card_eq inferInstance _]
          exact hn_D2
        exact build_gadget_two D_v h_proper_Dv hv0_notin_Dv h_sealed_Dv hn_D2' (by
          have h := h_size_D_of_not_C h_small_C'
          omega)

lemma two_cut_partition_card_sum
    {V : Type*} [Fintype V] [DecidableEq V]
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

lemma exists_smaller_side_of_two_cut
    {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) [Fintype S] (hS : Fintype.card S = 2)
    (C : Set V) [Fintype C] (hC : C ⊆ Sᶜ)
    [Fintype ↥((Sᶜ \ C) ∪ S)] [Fintype ↥(C ∪ S)] :
    2 * Fintype.card ↥(C ∪ S) ≤ Fintype.card V + 2 ∨
    2 * Fintype.card ↥((Sᶜ \ C) ∪ S) ≤ Fintype.card V + 2 := by
  have h_sum := two_cut_partition_card_sum S hS C hC
  omega

lemma two_cut_port_degree_partition
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (S : Set V) (p q : V) (hpq : p ≠ q) (hS : S = {p, q})
    (hadj_pq : ¬G.Adj p q)
    (C : Set V) (hC : C ⊆ Sᶜ)
    (hp_S : p ∈ S) :
    (G.induce (C ∪ S)).degree ⟨p, Or.inr hp_S⟩ +
    (G.induce ((Sᶜ \ C) ∪ S)).degree ⟨p, Or.inr hp_S⟩ = G.degree p := by
  classical
  let s1 : Set V := C ∪ S
  let s2 : Set V := (Sᶜ \ C) ∪ S

  have hp_not_adj_S : ∀ y ∈ S, ¬G.Adj p y := by
    intro y hy
    rw [hS, Set.mem_insert_iff, Set.mem_singleton_iff] at hy
    rcases hy with rfl | rfl
    · exact G.irrefl
    · exact hadj_pq

  have h_deg1 : (G.induce s1).degree ⟨p, Or.inr hp_S⟩ =
      ((G.neighborFinset p).filter (· ∈ C)).card := by
    rw [SimpleGraph.degree]
    have he : (SimpleGraph.induce s1 G).neighborFinset ⟨p, Or.inr hp_S⟩ ≃
        ((G.neighborFinset p).filter (· ∈ C)) := {
      toFun := fun ⟨⟨y, hy_s1⟩, hy_mem⟩ => by
        have hy_adj : G.Adj p y := by
          rw [SimpleGraph.mem_neighborFinset] at hy_mem
          exact hy_mem
        refine ⟨y, ?_⟩
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨hy_adj, ?_⟩
        rcases hy_s1 with hyC | hyS
        · exact hyC
        · exfalso; exact hp_not_adj_S y hyS hy_adj
      invFun := fun ⟨y, hy⟩ => by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        refine ⟨⟨y, Or.inl hy.2⟩, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hy.1
      left_inv := fun ⟨⟨y, hy_s1⟩, hy_mem⟩ => by ext; rfl
      right_inv := fun ⟨y, hy⟩ => by ext; rfl
    }
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr he

  have h_deg2 : (G.induce s2).degree ⟨p, Or.inr hp_S⟩ =
      ((G.neighborFinset p).filter (· ∈ (Sᶜ \ C : Set V))).card := by
    rw [SimpleGraph.degree]
    have he : (SimpleGraph.induce s2 G).neighborFinset ⟨p, Or.inr hp_S⟩ ≃
        ((G.neighborFinset p).filter (· ∈ (Sᶜ \ C : Set V))) := {
      toFun := fun ⟨⟨y, hy_s2⟩, hy_mem⟩ => by
        have hy_adj : G.Adj p y := by
          rw [SimpleGraph.mem_neighborFinset] at hy_mem
          exact hy_mem
        refine ⟨y, ?_⟩
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset]
        refine ⟨hy_adj, ?_⟩
        rcases hy_s2 with hyD | hyS
        · exact hyD
        · exfalso; exact hp_not_adj_S y hyS hy_adj
      invFun := fun ⟨y, hy⟩ => by
        rw [Finset.mem_filter, SimpleGraph.mem_neighborFinset] at hy
        refine ⟨⟨y, Or.inl hy.2⟩, ?_⟩
        rw [SimpleGraph.mem_neighborFinset]
        exact hy.1
      left_inv := fun ⟨⟨y, hy_s2⟩, hy_mem⟩ => by ext; rfl
      right_inv := fun ⟨y, hy⟩ => by ext; rfl
    }
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr he

  change (G.induce s1).degree ⟨p, Or.inr hp_S⟩ +
         (G.induce s2).degree ⟨p, Or.inr hp_S⟩ = G.degree p
  rw [h_deg1, h_deg2, ← Finset.card_union_of_disjoint]
  · congr 1
    ext x
    simp only [Finset.mem_union, Finset.mem_filter, SimpleGraph.mem_neighborFinset,
      Set.mem_diff, Set.mem_compl_iff]
    constructor
    · rintro (⟨hadj, hxC⟩ | ⟨hadj, ⟨hx_not_S, hx_not_C⟩⟩)
      · exact hadj
      · exact hadj
    · intro hadj
      have hx_not_S : x ∉ S := fun hxS => hp_not_adj_S x hxS hadj
      by_cases hxC : x ∈ C
      · exact Or.inl ⟨hadj, hxC⟩
      · exact Or.inr ⟨hadj, ⟨hx_not_S, hxC⟩⟩
  · rw [Finset.disjoint_left]
    intro x hx1 hx2
    simp only [Finset.mem_filter, Set.mem_diff] at hx1 hx2
    exact hx2.2.2 hx1.2


lemma two_cut_degree_two_of_one
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (h_cubic : ∀ v, G.degree v = 3)
    (S : Set V) (p q : V) (hpq : p ≠ q) (hS : S = {p, q})
    (hadj_pq : ¬G.Adj p q)
    (C : Set V) (hC : C ⊆ Sᶜ)
    (hp_S : p ∈ S)
    (h_deg1 : (G.induce (C ∪ S)).degree ⟨p, Or.inr hp_S⟩ = 1) :
    (G.induce ((Sᶜ \ C) ∪ S)).degree ⟨p, Or.inr hp_S⟩ = 2 := by
  have h_part := two_cut_port_degree_partition S p q hpq hS hadj_pq C hC hp_S
  have h_deg : G.degree p = 3 := h_cubic p
  omega

/-- Bundles an induced subgraph side `C ∪ {p, q}` into a `TwoAttachmentGadget` -/
def make_two_attachment_gadget
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (C : Set V) (p q : V) (hpq : p ≠ q)
    (hp_not_C : p ∉ C) (hq_not_C : q ∉ C)
    (h_sealed : ∀ w ∈ C, ∀ z, G.Adj w z → z ∉ C → z = p ∨ z = q)
    (hp_mem : p ∈ C ∪ ({p, q} : Set V))
    (hq_mem : q ∈ C ∪ ({p, q} : Set V))
    (hp_deg : (G.induce (C ∪ ({p, q} : Set V))).degree ⟨p, hp_mem⟩ = 2)
    (hq_deg : (G.induce (C ∪ ({p, q} : Set V))).degree ⟨q, hq_mem⟩ = 2)
    (h_int_deg : ∀ (v : V) (hv : v ∈ C),
      (G.induce (C ∪ ({p, q} : Set V))).degree ⟨v, Or.inl hv⟩ = 3)
    (h_size : 2 * Fintype.card ↥(C ∪ ({p, q} : Set V)) ≤ Fintype.card V + 2)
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

lemma two_cut_adjacent_port_degree_two
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (h_cubic : ∀ v : V, G.degree v = 3)
    (S : Set V) (p q : V) (hpq_ne : p ≠ q) (hS_eq : S = {p, q})
    (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
    (port_degree_ne_three : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∀ (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).degree ⟨x, hx⟩ ≠ 3)
    (port_has_neighbor : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∃ w ∈ K, G.Adj x w)
    (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S) (hxy : x ≠ y)
    (hadj_xy : G.Adj x y)
    (hx_mem_union : x ∈ K ∪ ({p, q} : Set V)) :
    (G.induce (K ∪ ({p, q} : Set V))).degree ⟨x, hx_mem_union⟩ = 2 := by
  let s : Set V := K ∪ S
  have hx_mem : x ∈ s := Set.mem_union_right K hx_S
  have hy_mem : y ∈ s := Set.mem_union_right K hy_S

  have hx_deg2_s : (G.induce s).degree ⟨x, hx_mem⟩ = 2 := by
    have h_le_3 : (G.induce s).degree ⟨x, hx_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).degree ⟨x, hx_mem⟩ ≤ G.degree x := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        dsimp only at h
        have huv : u = v := congrArg Subtype.val h
        ext
        exact huv
      rw [h_cubic x] at h_le; exact h_le
    have h_ne_3 := port_degree_ne_three x y hx_S hy_S hxy hx_mem
    obtain ⟨w, hw_K, hxw_adj⟩ := port_has_neighbor x y hx_S hy_S hxy
    have hw_s : w ∈ s := Set.mem_union_left S hw_K
    have hadj_xw : (G.induce s).Adj ⟨x, hx_mem⟩ ⟨w, hw_s⟩ := hxw_adj
    have hadj_xy_s : (G.induce s).Adj ⟨x, hx_mem⟩ ⟨y, hy_mem⟩ := hadj_xy
    have hw_ne_y : (⟨w, hw_s⟩ : s) ≠ ⟨y, hy_mem⟩ := by
      intro h
      have hw_eq : w = y := Subtype.ext_iff.mp h
      subst hw_eq
      exact hK_sub hw_K hy_S
    have h_ge_2 : 2 ≤ (G.induce s).degree ⟨x, hx_mem⟩ := by
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      let bad : Finset ((G.induce s).neighborSet ⟨x, hx_mem⟩) :=
        {⟨⟨w, hw_s⟩, hadj_xw⟩, ⟨⟨y, hy_mem⟩, hadj_xy_s⟩}
      have h_card : bad.card = 2 := by
        apply Finset.card_pair
        intro h; exact hw_ne_y (congrArg Subtype.val h)
      have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
      have h_le := Finset.card_le_card h_sub
      rwa [h_card, Finset.card_univ] at h_le
    have h_le_2 : (G.induce s).degree ⟨x, hx_mem⟩ ≤ 2 := by
      cases Nat.lt_or_eq_of_le h_le_3 with
      | inl h_lt => exact Nat.le_of_lt_succ h_lt
      | inr h_eq => exact False.elim (h_ne_3 h_eq)
    exact le_antisymm h_le_2 h_ge_2

  have hs_eq' : K ∪ ({p, q} : Set V) = s := by
    change K ∪ {p, q} = K ∪ S
    rw [hS_eq]

  have h_eq : (G.induce (K ∪ ({p, q} : Set V))).degree ⟨x, hx_mem_union⟩ =
              (G.induce s).degree ⟨x, hx_mem⟩ := by
    rw [SimpleGraph.degree, SimpleGraph.degree]
    have he : ↥((SimpleGraph.induce (K ∪ ({p, q} : Set V)) G).neighborFinset ⟨x, hx_mem_union⟩) ≃
              ↥((SimpleGraph.induce s G).neighborFinset ⟨x, hx_mem⟩) := {
      toFun := fun ⟨⟨w, hw1⟩, hw_adj⟩ => by
        have hw_adj' : G.Adj x w := by
          rwa [SimpleGraph.mem_neighborFinset] at hw_adj
        have hw2 : w ∈ s := hs_eq' ▸ hw1
        refine ⟨⟨w, hw2⟩, ?_⟩
        rwa [SimpleGraph.mem_neighborFinset]
      invFun := fun ⟨⟨w, hw2⟩, hw_adj⟩ => by
        have hw_adj' : G.Adj x w := by
          rwa [SimpleGraph.mem_neighborFinset] at hw_adj
        have hw1 : w ∈ K ∪ ({p, q} : Set V) := hs_eq'.symm ▸ hw2
        refine ⟨⟨w, hw1⟩, ?_⟩
        rwa [SimpleGraph.mem_neighborFinset]
      left_inv := fun _ => by ext; rfl
      right_inv := fun _ => by ext; rfl
    }
    rw [← Fintype.card_coe, ← Fintype.card_coe]
    exact Fintype.card_congr he

  exact h_eq.trans hx_deg2_s

lemma induced_degree_of_sealed
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (U : Set V) (v : V) (hv : v ∈ U)
    (h_sealed : ∀ w, G.Adj v w → w ∈ U) :
    (G.induce U).degree ⟨v, hv⟩ = G.degree v := by
  rw [SimpleGraph.degree, SimpleGraph.degree]
  have he : ↥((G.induce U).neighborFinset ⟨v, hv⟩) ≃ ↥(G.neighborFinset v) := {
    toFun := fun ⟨⟨w, _⟩, hw_adj⟩ => ⟨w, by rwa [SimpleGraph.mem_neighborFinset] at hw_adj ⊢⟩
    invFun := fun ⟨w, hw_adj⟩ => by
      have hw_adj' : G.Adj v w := by rwa [SimpleGraph.mem_neighborFinset] at hw_adj
      have hw_U : w ∈ U := h_sealed w hw_adj'
      refine ⟨⟨w, hw_U⟩, ?_⟩
      rwa [SimpleGraph.mem_neighborFinset]
    left_inv := fun _ => by ext; rfl
    right_inv := fun _ => by ext; rfl
  }
  rw [← Fintype.card_coe, ← Fintype.card_coe]
  exact Fintype.card_congr he

lemma degree_induce_congr {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B : Set V} (hAB : A = B) (v : V) (hvA : v ∈ A) (hvB : v ∈ B) :
    (G.induce A).degree ⟨v, hvA⟩ = (G.induce B).degree ⟨v, hvB⟩ := by
  have e : (G.induce A).neighborSet ⟨v, hvA⟩ ≃ (G.induce B).neighborSet ⟨v, hvB⟩ := {
    toFun := fun ⟨⟨x, hx⟩, hadj⟩ => ⟨⟨x, hAB ▸ hx⟩, hadj⟩
    invFun := fun ⟨⟨x, hx⟩, hadj⟩ => ⟨⟨x, hAB.symm ▸ hx⟩, hadj⟩
    left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
    right_inv := fun _ => Subtype.ext (Subtype.ext rfl)
  }
  rw [← card_neighborSet_eq_degree_explicit _ _ _]
  rw [Fintype.card_congr e]
  rw [card_neighborSet_eq_degree_explicit]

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
lemma cut_shift_gadget_both [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)]
    (p q : V) (hp_S : p ∈ S) (hq_S : q ∈ S) (hpq_ne : p ≠ q)
    (hS_eq : S = {p, q}) (hnadj_pq : ¬ G.Adj p q)
    (C : Set V) [Fintype C]
    (hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S)
    (h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S)
    (s : Set V) (hs_eq : s = C ∪ S) [Fintype s]
    [∀ v : s, Fintype ((G.induce s).neighborSet v)]
    (hp_mem : p ∈ s) (hq_mem : q ∈ s)
    (hp_one : (G.induce s).degree ⟨p, hp_mem⟩ = 1)
    (hq_one : (G.induce s).degree ⟨q, hq_mem⟩ = 1)
    (h_size : 2 * Fintype.card ↥s ≤ Fintype.card V + 2) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  classical
  have h_cubic : ∀ v : V, G.degree v = 3 := by
    intro v
    convert h_min.right v

  have : Fintype C := inferInstance
  have (v : C) : Fintype ((G.induce C).neighborSet v) := Subtype.fintype _

  -- A degree-1 port has a unique neighbour, and it lies in C.
  have h_port : ∀ (x y : V) (hx_s : x ∈ s), S = {x, y} → ¬ G.Adj x y →
      (G.induce s).degree ⟨x, hx_s⟩ = 1 →
      ∃ w, w ∈ C ∧ G.Adj x w ∧ ∀ z ∈ C, G.Adj x z → z = w := by
    intro x y hx_s hSxy hnadj hx_one
    have hx_one_fin : ((G.induce s).neighborFinset ⟨x, hx_s⟩).card = 1 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hx_one]
    obtain ⟨⟨w, hw_s⟩, hw_uniq⟩ := Finset.card_eq_one.mp hx_one_fin
    have hxw_adj : G.Adj x w := by
      have h_mem :
          (⟨w, hw_s⟩ : s) ∈ (G.induce s).neighborFinset ⟨x, hx_s⟩ := by
        rw [hw_uniq]
        exact Finset.mem_singleton_self _

      have h_adj :
          (G.induce s).Adj ⟨x, hx_s⟩ ⟨w, hw_s⟩ := by
        exact (SimpleGraph.mem_neighborFinset _ _ _).mp h_mem

      exact h_adj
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
    have hz_mem : (⟨z, hz_s⟩ : s) ∈ (G.induce s).neighborFinset ⟨x, hx_s⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hxz
    rw [hw_uniq, Finset.mem_singleton] at hz_mem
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
        rw [SimpleGraph.card_neighborFinset_eq_degree, h_cubic w]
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
    have h_pre := minimal_ce_no_cut_vertex G h_min w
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

  have h_deg_rest' : ∀ v : C, (v : V) ≠ w → (v : V) ≠ w' →
      (G.induce C).degree v = 3 := by
    intro ⟨v, hv_C⟩ hv_ne_w hv_ne_w'
    have h_all : ∀ z, G.Adj v z → z ∈ C := h_sealed' v hv_C hv_ne_w hv_ne_w'
    have h_eq : (G.induce C).degree ⟨v, hv_C⟩ = G.degree v := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      apply Fintype.card_congr
      exact {
        toFun := fun a => ⟨a.1.1, a.2⟩
        invFun := fun a => ⟨⟨a.1, h_all a.1 a.2⟩, a.2⟩
        left_inv := fun _ => Subtype.ext (Subtype.ext rfl)
        right_inv := fun _ => Subtype.ext rfl
      }
    rw [h_eq, h_cubic v]

  -- A vertex of C whose only S-neighbour is y has degree 2 in G[C].
  have h_port_deg : ∀ (x y : V) (hx_C : x ∈ C), y ∈ S → G.Adj x y →
      (∀ y' ∈ S, G.Adj x y' → y' = y) →
      (G.induce C).degree ⟨x, hx_C⟩ = 2 := by
    intro x y hx_C hy_S hxy hy_uniq
    have hy_not_C : y ∉ C := fun h => hC_sub h hy_S
    have e_split :
        {a : G.neighborSet x // (a : V) = y} ⊕
        {a : G.neighborSet x // (a : V) ≠ y} ≃ G.neighborSet x :=
      Equiv.sumCompl (fun (a : G.neighborSet x) => (a : V) = y)
    have h_left : Fintype.card {a : G.neighborSet x // (a : V) = y} = 1 := by
      apply Fintype.card_eq_one_iff.mpr
      refine ⟨⟨⟨y, hxy⟩, rfl⟩, ?_⟩
      rintro ⟨⟨a, ha⟩, ha_eq⟩
      ext
      exact ha_eq
    have e_right : {a : G.neighborSet x // (a : V) ≠ y} ≃
        (G.induce C).neighborSet ⟨x, hx_C⟩ := {
      toFun := fun ⟨⟨a, ha_adj⟩, ha_ne⟩ =>
        ⟨⟨a, by
          by_cases ha_C : a ∈ C
          · exact ha_C
          · exact False.elim
              (ha_ne (hy_uniq a (h_sealed_C x hx_C a ha_adj ha_C) ha_adj))⟩, ha_adj⟩
      invFun := fun ⟨⟨a, ha_C⟩, ha_adj⟩ =>
        ⟨⟨a, ha_adj⟩, fun hc => hy_not_C (by
          have h' : a = y := hc
          rw [← h']; exact ha_C)⟩
      left_inv := by intro t; ext; rfl
      right_inv := by intro t; ext; rfl
    }
    have h_card_G : Fintype.card (G.neighborSet x) = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic x]
    have h_sum := Fintype.card_congr e_split
    rw [Fintype.card_sum, h_left, Fintype.card_congr e_right] at h_sum
    rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
    omega

  have h_deg_w : (G.induce C).degree ⟨w, hw_C⟩ = 2 := by
    refine h_port_deg w p hw_C hp_S hpw_adj.symm ?_
    intro y' hy'_S hwy'
    have hy' := hy'_S
    rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hy'
    rcases hy' with hyp | hyq
    · exact hyp
    · exfalso
      have hwq : G.Adj w q := hyq ▸ hwy'
      exact hw_ne (hw'_uniq w hw_C hwq.symm)

  have h_deg_w' : (G.induce C).degree ⟨w', hw'_C⟩ = 2 := by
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

  let gadget' : TwoAttachmentGadget G := {
    s := C
    p := w
    q := w'
    hp_mem := hw_C
    hq_mem := hw'_C
    h_ne := hw_ne
    h_proper := h_proper'
    h_deg_p := by convert h_deg_w
    h_deg_q := by convert h_deg_w'
    h_deg_rest := by
      intro v hv_w hv_q
      convert h_deg_rest' v hv_w hv_q
    h_sealed := h_sealed'
    h_size := by
      have h_le : 2 * Fintype.card ↥C ≤ Fintype.card V + 2 := by omega
      convert h_le using 2
      exact fintype_card_eq _ _
  }
  refine ⟨gadget', ?_⟩

  -- Interior nonempty: w has two distinct neighbours in C, at most one is w'.
  have h_card_2 : ((G.induce C).neighborFinset ⟨w, hw_C⟩).card = 2 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, h_deg_w]
  obtain ⟨⟨v1, hv1_C⟩, ⟨v2, hv2_C⟩, hv1_mem, hv2_mem, hv12_ne⟩ :=
    Finset.one_lt_card_iff.mp
      (by omega : 1 < ((G.induce C).neighborFinset ⟨w, hw_C⟩).card)
  have hv1_adj : G.Adj w v1 := by
    have h_adj :
        (G.induce C).Adj ⟨w, hw_C⟩ ⟨v1, hv1_C⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hv1_mem
    simpa [SimpleGraph.induce_adj] using h_adj

  have hv2_adj : G.Adj w v2 := by
    have h_adj :
        (G.induce C).Adj ⟨w, hw_C⟩ ⟨v2, hv2_C⟩ :=
      (SimpleGraph.mem_neighborFinset _ _ _).mp hv2_mem
    simpa [SimpleGraph.induce_adj] using h_adj
  have hv12_val_ne : v1 ≠ v2 := fun h => hv12_ne (Subtype.ext h)
  have hv1_ne_w : v1 ≠ w := hv1_adj.ne.symm
  have hv2_ne_w : v2 ≠ w := hv2_adj.ne.symm

  by_cases hv1_eq : v1 = w'
  · refine ⟨v2, ?_⟩
    have hv2_ne_w' : v2 ≠ w' := fun h => hv12_val_ne (hv1_eq.trans h.symm)
    refine ⟨hv2_C, fun h => ?_⟩
    have h_or : v2 = w ∨ v2 = w' := by
      have h' := h
      rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
    rcases h_or with h2w | h2w'
    · exact hv2_ne_w h2w
    · exact hv2_ne_w' h2w'
  · refine ⟨v1, ?_⟩
    refine ⟨hv1_C, fun h => ?_⟩
    have h_or : v1 = w ∨ v1 = w' := by
      have h' := h
      rwa [Set.mem_insert_iff, Set.mem_singleton_iff] at h'
    rcases h_or with h1w | h1w'
    · exact hv1_ne_w h1w
    · exact hv1_eq h1w'

lemma exists_gadget_of_component
    {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    [(v : V) → Fintype (G.neighborSet v)]
    (h_min : IsCubicMinimalCounterExample G)
    (h_cubic : ∀ v : V, G.degree v = 3)
    (S : Set V) (p q : V) (hpq_ne : p ≠ q) (hS_eq : S = {p, q})
    (hp_S : p ∈ S) (hq_S : q ∈ S)
    (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
    (h_sealed_K : ∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S)
    (u_in : V) (hu_in : u_in ∈ K)
    (u_out : V) (hu_out_Sc : u_out ∈ Sᶜ) (hu_out_not_K : u_out ∉ K)
    (h_size_K : 2 * Fintype.card ↥(K ∪ S) ≤ Fintype.card V + 2)
    (port_degree_ne_three : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∀ (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).degree ⟨x, hx⟩ ≠ 3)
    (port_has_neighbor : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∃ w ∈ K, G.Adj x w) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  let s : Set V := K ∪ S
  have hp_mem : p ∈ s := Set.mem_union_right K hp_S
  have hq_mem : q ∈ s := Set.mem_union_right K hq_S

  have h_other : ∃ u, u ∉ K ∧ u ≠ p ∧ u ≠ q := by
    refine ⟨u_out, hu_out_not_K, ?_, ?_⟩
    · rintro rfl; exact hu_out_Sc hp_S
    · rintro rfl; exact hu_out_Sc hq_S

  have h_int_deg : ∀ (v : V) (hv : v ∈ K),
      (G.induce (K ∪ ({p, q} : Set V))).degree ⟨v, Set.mem_union_left _ hv⟩ = 3 := by
    intro v hv
    have hv_U : v ∈ K ∪ ({p, q} : Set V) := Set.mem_union_left _ hv
    have h_closed : ∀ w, G.Adj v w → w ∈ K ∪ ({p, q} : Set V) := by
      intro w hw
      by_cases hwK : w ∈ K
      · exact Set.mem_union_left _ hwK
      · have hwS := h_sealed_K v hv w hw hwK
        rw [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hwS
        exact Set.mem_union_right _ hwS
    have h_ind := induced_degree_of_sealed (K ∪ {p, q}) v hv_U h_closed
    have h_final := h_ind.trans (h_cubic v)
    convert h_final

  have h_sealed_make : ∀ w ∈ K, ∀ z, G.Adj w z → z ∉ K → z = p ∨ z = q := by
    intro w hw z hz hznK
    have hzS := h_sealed_K w hw z hz hznK
    rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at hzS

  by_cases hadj_pq : G.Adj p q
  · -- Subcase 1: p adjacent to q -> both degrees = 2
    have hp_deg2 := two_cut_adjacent_port_degree_two h_cubic S p q hpq_ne hS_eq
      K hK_sub port_degree_ne_three port_has_neighbor
      p q hp_S hq_S hpq_ne hadj_pq (Or.inr (by simp))

    have hq_deg2 := two_cut_adjacent_port_degree_two h_cubic S p q hpq_ne hS_eq
      K hK_sub port_degree_ne_three port_has_neighbor
      q p hq_S hp_S hpq_ne.symm hadj_pq.symm (Or.inr (by simp))

    have h_size' : 2 * Fintype.card ↥(K ∪ ({p, q} : Set V)) ≤ Fintype.card V + 2 := by
      have h_union : (K ∪ ({p, q} : Set V)) = K ∪ S := by
        rw [hS_eq]
      have h_card_eq : Fintype.card ↥(K ∪ ({p, q} : Set V)) = Fintype.card ↥(K ∪ S) :=
        Fintype.card_congr (Equiv.subtypeEquivRight (fun x => by rw [h_union]))

      omega
    -- USE HELPER 1: make_two_attachment_gadget
    let E := make_two_attachment_gadget K p q hpq_ne
      (fun h => (hK_sub h) hp_S) (fun h => (hK_sub h) hq_S)
      h_sealed_make (Or.inr (by simp)) (Or.inr (by simp))
      hp_deg2 hq_deg2 h_int_deg h_size' h_other
    refine ⟨E, ⟨u_in, ?_⟩⟩
    rw [Set.mem_diff]
    refine ⟨Or.inl hu_in, ?_⟩
    intro h_pq
    rcases Set.mem_insert_iff.mp h_pq with rfl | h_q
    · exact (hK_sub hu_in) hp_S
    · have h_eq : u_in = q := Set.mem_singleton_iff.mp h_q
      subst h_eq
      exact (hK_sub hu_in) hq_S

  · -- Subcase 2: ¬G.Adj p q
    have h_deg_p_pos : 0 < (G.induce s).degree ⟨p, hp_mem⟩ := by
      obtain ⟨w, hw_K, hpw_adj⟩ := port_has_neighbor p q hp_S hq_S hpq_ne
      have hw_s : w ∈ s := Set.mem_union_left S hw_K
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_s⟩, hpw_adj⟩⟩
    have h_deg_q_pos : 0 < (G.induce s).degree ⟨q, hq_mem⟩ := by
      obtain ⟨w, hw_K, hqw_adj⟩ := port_has_neighbor q p hq_S hp_S hpq_ne.symm
      have hw_s : w ∈ s := Set.mem_union_left S hw_K
      rw [← SimpleGraph.card_neighborSet_eq_degree]
      exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_s⟩, hqw_adj⟩⟩

    have h_deg_p_le3 : (G.induce s).degree ⟨p, hp_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).degree ⟨p, hp_mem⟩ ≤ G.degree p := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        obtain rfl : u = v := Subtype.ext_iff.mp h
        obtain rfl : hu = hv := Subsingleton.elim _ _
        obtain rfl : hu_adj = hv_adj := Subsingleton.elim _ _
        rfl
      rw [h_cubic p] at h_le; exact h_le

    have h_deg_q_le3 : (G.induce s).degree ⟨q, hq_mem⟩ ≤ 3 := by
      have h_le : (G.induce s).degree ⟨q, hq_mem⟩ ≤ G.degree q := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        obtain rfl : u = v := Subtype.ext_iff.mp h
        obtain rfl : hu = hv := Subsingleton.elim _ _
        obtain rfl : hu_adj = hv_adj := Subsingleton.elim _ _
        rfl
      rw [h_cubic q] at h_le; exact h_le

    have h_deg_p_ne3 := port_degree_ne_three p q hp_S hq_S hpq_ne hp_mem
    have h_deg_q_ne3 := port_degree_ne_three q p hq_S hp_S hpq_ne.symm hq_mem

    have hs_eq : s = K ∪ ({p, q} : Set V) := by
      change K ∪ S = K ∪ {p, q}
      rw [hS_eq]

    -- Branch directly on the set expected by the gadget:
    let s_target : Set V := K ∪ ({p, q} : Set V)
    have hp_mem' : p ∈ s_target := Or.inr (Set.mem_insert p {q})
    have hq_mem' : q ∈ s_target := Or.inr (Set.mem_insert_of_mem p (Set.mem_singleton q))

    by_cases h_both_two : (G.induce s_target).degree ⟨p, hp_mem'⟩ = 2 ∧
                          (G.induce s_target).degree ⟨q, hq_mem'⟩ = 2
    · obtain ⟨hp_deg2', hq_deg2'⟩ := h_both_two
      -- hp_deg2' and hq_deg2' are ALREADY on K ∪ {p, q}!
      have hs_eq' : s = K ∪ ({p, q} : Set V) := by
        change K ∪ S = K ∪ {p, q}
        rw [hS_eq]

      have h_size' : 2 * Fintype.card ↥(K ∪ ({p, q} : Set V)) ≤ Fintype.card V + 2 := by
        have h := h_size_K
        rw [hS_eq] at h
        convert h


      -- USE HELPER 1: make_two_attachment_gadget on (2, 2) side
      let E := make_two_attachment_gadget K p q hpq_ne
        (fun h => (hK_sub h) hp_S) (fun h => (hK_sub h) hq_S)
        h_sealed_make (Or.inr (by simp)) (Or.inr (by simp))
        hp_deg2' hq_deg2' h_int_deg h_size' h_other
      refine ⟨E, ⟨u_in, ?_⟩⟩
      rw [Set.mem_diff]
      refine ⟨Or.inl hu_in, ?_⟩
      intro h_pq
      rcases Set.mem_insert_iff.mp h_pq with rfl | h_q
      · exact (hK_sub hu_in) hp_S
      · have h_eq : u_in = q := Set.mem_singleton_iff.mp h_q
        subst h_eq
        exact (hK_sub hu_in) hq_S

    · push Not at h_both_two
      have h_ne3_p : (SimpleGraph.induce s G).degree ⟨p, hp_mem⟩ ≠ 3 := h_deg_p_ne3
      have h_ne3_q : (SimpleGraph.induce s G).degree ⟨q, hq_mem⟩ ≠ 3 := h_deg_q_ne3

      have hp_cases : (G.induce s).degree ⟨p, hp_mem⟩ = 1 ∨ (G.induce s).degree ⟨p, hp_mem⟩ = 2 := by
        have h1 := h_deg_p_pos
        have h2 := h_deg_p_le3
        have h3 := h_ne3_p
        omega

      have hq_cases : (G.induce s).degree ⟨q, hq_mem⟩ = 1 ∨ (G.induce s).degree ⟨q, hq_mem⟩ = 2 := by
        have h1 := h_deg_q_pos
        have h2 := h_deg_q_le3
        have h3 := h_ne3_q
        omega

      rcases hp_cases with hp1 | hp2
      · rcases hq_cases with hq1 | hq2
        · -- Both degrees = 1: shift both ports into K
          have : Nonempty V := ⟨p⟩
          exact cut_shift_gadget_both G h_min S p q hp_S hq_S hpq_ne hS_eq hadj_pq
            K hK_sub h_sealed_K s rfl hp_mem hq_mem hp1 hq1 h_size_K

        · -- Deg p = 1, Deg q = 2: cut-shift on p
          have : Nonempty V := ⟨p⟩
          exact cut_shift_gadget G h_min S p q hp_S hq_S hpq_ne hS_eq hadj_pq
            K hK_sub h_sealed_K s rfl hp_mem hq_mem hp1 hq2 h_size_K

      · -- Subcase: deg q = 2
        rcases hq_cases with hq1 | hq2
        · -- deg q = 1, deg p = 2: cut-shift on q, roles swapped
          have : Nonempty V := ⟨p⟩
          have hS_eq' : S = {q, p} := by rw [hS_eq]; exact Set.pair_comm p q
          exact cut_shift_gadget G h_min S q p hq_S hp_S hpq_ne.symm hS_eq'
            (fun h => hadj_pq h.symm) K hK_sub h_sealed_K s rfl
            hq_mem hp_mem hq1 hp2 h_size_K
        · -- both degree 2: contradicts h_both_two
          exfalso
          have hp2' : (G.induce s_target).degree ⟨p, hp_mem'⟩ = 2 := by
            calc (G.induce s_target).degree ⟨p, hp_mem'⟩
                = (G.induce s).degree ⟨p, hp_mem⟩ := by
                  convert degree_induce_congr G hs_eq.symm p hp_mem' hp_mem
              _ = 2 := by convert hp2
          have hq2' : (G.induce s_target).degree ⟨q, hq_mem'⟩ = 2 := by
            calc (G.induce s_target).degree ⟨q, hq_mem'⟩
                = (G.induce s).degree ⟨q, hq_mem⟩ := by
                  convert degree_induce_congr G hs_eq.symm q hq_mem' hq_mem
              _ = 2 := by convert hq2
          exact h_both_two hp2' hq2'

theorem exists_gadget_of_cut [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)]
    (hS_card : Fintype.card S ≤ 2)
    (h_disc : ¬(G.induce Sᶜ).Preconnected) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  have h_no_cut_vertex := minimal_ce_no_cut_vertex G h_min
  have h_conn := minimal_counterexample_connected G h_min
  have h_cubic : ∀ v : V, G.degree v = 3 := by intro v; convert h_min.right v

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
        ext z; simp only [Set.mem_singleton_iff]; constructor
        · intro hz; exact congrArg Subtype.val (hv_uniq ⟨z, hz⟩)
        · rintro rfl; exact hv_S
      rw [hS_eq] at h_disc; exact h_disc (h_no_cut_vertex v)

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

  -- Canonical Fintype instance for cardinality bounds
  let fintypeS_canonical : Fintype S :=
    @Subtype.fintype V (fun x : V => x ∈ S)
      (fun x => Classical.propDecidable (x ∈ S)) (inferInstance : Fintype V)
  have hS_card_canonical : @Fintype.card S fintypeS_canonical = 2 := by
    have hS_card_canonical : @Fintype.card S fintypeS_canonical = 2 := by
      rw [fintype_card_eq fintypeS_canonical _]
      exact hS_card_eq
    exact hS_card_canonical

  -- USE HELPER 4: exists_smaller_side_of_two_cut chooses the gadget side
  have h_small_choices := exists_smaller_side_of_two_cut S hS_card_canonical C hC_sub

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
  have port_degree_ne_three_gen : ∀ (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
      (h_sealed : ∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S)
      (u_other : V) (hu_other_Sc : u_other ∈ Sᶜ) (hu_other_not_K : u_other ∉ K)
      (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S) (hxy : x ≠ y)
      (hx : x ∈ K ∪ S), (G.induce (K ∪ S)).degree ⟨x, hx⟩ ≠ 3 := by
    intro K hK_sub h_sealed u_other hu_other_Sc hu_other_not_K x y hx_S hy_S hxy hx h_deg3
    let sK : Set V := K ∪ S
    let emb : (G.induce sK).neighborSet ⟨x, hx⟩ ↪ G.neighborSet x :=
      ⟨fun w => ⟨w.1.1, w.2⟩, by
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        have huv : u = v := congrArg Subtype.val h
        ext; exact huv⟩
    have h_card_s : Fintype.card ((G.induce sK).neighborSet ⟨x, hx⟩) = 3 := by
      rwa [card_neighborSet_eq_degree_explicit]
    have h_card_G : Fintype.card (G.neighborSet x) = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic x]
    have h_bij : Function.Bijective ⇑emb :=
      (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, by rw [h_card_s, h_card_G]⟩
    have h_all_in_s : ∀ w : V, G.Adj x w → w ∈ sK := by
      intro w hadj
      obtain ⟨⟨⟨v, hv⟩, _⟩, heq⟩ := h_bij.surjective ⟨w, hadj⟩
      have : v = w := congrArg Subtype.val heq
      subst this; exact hv

    let D : Set V := Sᶜ \ K
    have hu_other_D : u_other ∈ D := ⟨hu_other_Sc, hu_other_not_K⟩

    have h_no_adj_D : ∀ w ∈ D, ¬ G.Adj w x := by
      intro w hw hadj
      have hw_s := h_all_in_s w hadj.symm
      rcases hw_s with (hw_K | hw_S)
      · exact hw.2 hw_K
      · exact hw.1 hw_S

    have h_closed_in_D : ∀ w ∈ D, ∀ z : V, z ≠ y → G.Adj w z → z ∈ D := by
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

    have h_walk_in_D : ∀ (a b : ↥({y}ᶜ : Set V)),
        (G.induce ({y}ᶜ : Set V)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
      intro a b p_walk
      induction p_walk with
      | nil => intro ha; exact ha
      | @cons u v w hadj _ ih =>
        intro ha
        have hadj_G : G.Adj u.1 v.1 := hadj
        have hv_ne : v.1 ≠ y := v.2
        have hv_D : v.1 ∈ D := h_closed_in_D u.1 ha v.1 hv_ne hadj_G
        exact ih hv_D

    have h_reach_in_D : ∀ (v : ↥({y}ᶜ : Set V)),
        (G.induce ({y}ᶜ : Set V)).Reachable ⟨u_other, hu_other_ne_y⟩ v → v.1 ∈ D := by
      rintro ⟨v, hv_ne⟩ ⟨p_walk⟩
      exact h_walk_in_D ⟨u_other, hu_other_ne_y⟩ ⟨v, hv_ne⟩ p_walk hu_other_D

    have hx_ne_y : (x : V) ≠ y := hxy
    have hx_not_D : x ∉ D := fun hx_D => hx_D.1 hx_S
    have h_preconn : (G.induce ({y}ᶜ : Set V)).Preconnected := h_no_cut_vertex y
    have h_reach := h_preconn ⟨u_other, hu_other_ne_y⟩ ⟨x, hx_ne_y⟩
    have hx_in_D : x ∈ D := h_reach_in_D ⟨x, hx_ne_y⟩ h_reach
    exact hx_not_D hx_in_D

  have port_has_neighbor_gen : ∀ (K : Set V) (hK_sub : ∀ ⦃x : V⦄, x ∈ K → x ∉ S)
      (h_sealed : ∀ w ∈ K, ∀ z : V, G.Adj w z → z ∉ K → z ∈ S)
      (u_in : V) (hu_in : u_in ∈ K) (hu_in_Sc : u_in ∈ Sᶜ)
      (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S) (hxy : x ≠ y),
      ∃ w ∈ K, G.Adj x w := by
    intro K hK_sub h_sealed u_in hu_in hu_in_Sc x y hx_S hy_S hxy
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
    have h_walk : ∀ (a b : ↥({y}ᶜ : Set V)),
        (G.induce ({y}ᶜ : Set V)).Walk a b → a.1 ∈ K → b.1 ∈ K := by
      intro a b p_walk
      induction p_walk with
      | nil => intro ha; exact ha
      | @cons u v w hadj _ ih =>
        intro ha
        have hadj_G : G.Adj u.1 v.1 := hadj
        have hv_ne : v.1 ≠ y := v.2
        have hv_K : v.1 ∈ K := h_closed u.1 ha v.1 hv_ne hadj_G
        exact ih hv_K
    have hx_ne_y : x ≠ y := hxy
    have hx_not_K : x ∉ K := fun hx_K => (hK_sub hx_K) hx_S
    have h_preconn : (G.induce ({y}ᶜ : Set V)).Preconnected := h_no_cut_vertex y
    have h_reach := h_preconn ⟨u_in, hu_in_ne_y⟩ ⟨x, hx_ne_y⟩
    obtain ⟨p_walk⟩ := h_reach
    have hx_in_K : x ∈ K := h_walk ⟨u_in, hu_in_ne_y⟩ ⟨x, hx_ne_y⟩ p_walk hu_in
    exact hx_not_K hx_in_K

  rcases h_small_choices with h_size_C | h_size_D
  · exact exists_gadget_of_component h_min h_cubic S p q hpq_ne hS_eq hp_S hq_S
      C hC_sub h_sealed_C u1 hu1_in_C u2 hu2_Sc hu2_notin_C
      (by convert h_size_C using 2; exact fintype_card_eq _ _)
      (port_degree_ne_three_gen C hC_sub h_sealed_C u2 hu2_Sc hu2_notin_C)
      (port_has_neighbor_gen C hC_sub h_sealed_C u1 hu1_in_C hu1_Sc)

  · exact exists_gadget_of_component h_min h_cubic S p q hpq_ne hS_eq hp_S hq_S
      D hD_sub h_sealed_D u2 hu2_in_D u1 hu1_Sc hu1_notin_D
      (by convert h_size_D using 2; exact fintype_card_eq _ _)
      (port_degree_ne_three_gen D hD_sub h_sealed_D u1 hu1_Sc hu1_notin_D)
      (port_has_neighbor_gen D hD_sub h_sealed_D u2 hu2_in_D hu2_Sc)



/-- Standard vertex 3-connectivity: deleting any set of at most 2 vertices
    leaves the remaining induced subgraph connected. -/
def IsThreeConnected (H : SimpleGraph V) : Prop :=
  H.Connected ∧ ∀ (S : Set V) [Fintype S],
    Fintype.card S ≤ 2 → (H.induce (Sᶜ : Set V)).Connected


/-- **Final Theorem**: The minimal counterexample to the Erdős–Gyárfás
    conjecture is 3-connected.

    Proof Strategy:
    1. If `G` has a 2-vertex cut `{u, v}`, deleting `{u, v}` disconnects `G`
       into two or more components.
    2. Minimality under induced subgraphs (Lemma 0.1) forces one of the
       components together with `{u, v}` to form a valid, sealed
       `TwoAttachmentGadget` with nonempty interior.
    3. The existence of such a gadget contradicts `two_attachment_gadget_impossible`.
    4. Hence no 2-cut exists, establishing 3-connectivity. -/
theorem minimal_counterexample_is_three_connected [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G) :
    IsThreeConnected G := by
  classical
  refine ⟨minimal_counterexample_connected G h_min, ?_⟩
  intro S _ hS_card
  by_contra h_not_conn
  obtain ⟨E, h_nonempty⟩ :=
    exists_gadget_of_cut G h_min S hS_card (by
      intro h_pre
      apply h_not_conn
      refine { preconnected := h_pre, nonempty := ?_ }
      have v : V := Classical.arbitrary V
      have h_deg : G.degree v = 3 := by
        convert h_min.2 v
      have h_lt : G.degree v < Fintype.card V := by
        convert G.degree_lt_card_verts v
      have h_compl : Fintype.card ↑(Sᶜ) = Fintype.card V - Fintype.card ↑S :=
        Fintype.card_compl_set S
      have h_pos : 0 < Fintype.card ↑(Sᶜ) := by omega
      exact Fintype.card_pos_iff.mp h_pos)

  exact two_attachment_gadget_impossible G h_min E h_nonempty

#print axioms minimal_counterexample_is_three_connected
#print axioms minimal_ce_no_cut_vertex

end DavidNohejl.Erdos.EP64
