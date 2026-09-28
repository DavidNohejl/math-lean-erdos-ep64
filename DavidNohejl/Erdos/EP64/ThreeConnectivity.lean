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
        w.length = shift := by
  classical
  obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ := E.exists_unique_ext_neighbor_p G h_extP
  obtain ⟨u_q, hu_q_adj, hu_q_notin, hu_q_uniq⟩ := E.exists_unique_ext_neighbor_q G h_extQ
  by_cases h_eq : u_p = u_q
  · -- Branch 0: u_p = u_q. The walk p - u_p - q has length 2 = 2^1.
    subst h_eq
    let w_step2 : G.Walk u_p E.q := SimpleGraph.Walk.cons hu_q_adj.symm SimpleGraph.Walk.nil
    let w : G.Walk E.p E.q := SimpleGraph.Walk.cons hu_p_adj w_step2
    refine ⟨2, ⟨1, le_rfl, Or.inl rfl⟩, w, ?_, ?_, rfl⟩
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
      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len⟩ :=
        TwoAttachmentGadget.path_sandwich_ends G E hu_p_adj hu_q_adj w_mid hw_mid_path hw_mid_supp
      refine ⟨3, ⟨1, le_rfl, Or.inr rfl⟩, w_full, hw_full_path, hw_full_supp, ?_⟩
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

      obtain ⟨w_rem, hw_rem_path, hw_rem_len, hw_rem_no_synth⟩ :=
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

      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len⟩ :=
        E.path_sandwich_ends G hu_p_adj hu_q_adj w_mid hw_mid_path hw_mid_supp

      refine ⟨2 ^ k + 1, ⟨k, hk_ge1, Or.inr rfl⟩, w_full, hw_full_path, hw_full_supp, ?_⟩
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
  obtain ⟨shift, ⟨k, hk, hshift⟩, w_ext, hw_ext_path, hw_ext_supp, hw_ext_len⟩ :=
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
    and every vertex of `C` other than `w` has full degree 3 while `w` itself
    has degree 2 within `G.induce C` — i.e. `C` is a "pendant" component
    hanging off `v0` by exactly one edge — then this cannot happen in a
    minimal counterexample.

    STATUS: not proved. The natural approach is the "doubling" construction
    (two disjoint copies of `G.induce C`, glued by a new edge between the two
    images of `w`, restoring degree 3 everywhere), which needs
    `2 * Fintype.card C < Fintype.card V` to actually shrink the vertex
    count — i.e. `C` must be the *smaller* side of the split. That is NOT
    hypothesized below and is NOT obviously true in general; it is the open
    question flagged in the chat ("does minimality force the pendant piece
    to be the smaller side?"). Resolve that first, or find a repair that
    doesn't need a cardinality comparison at all (e.g. some variant of vertex
    suppression at `w` instead of doubling — but `w` has degree 2 with both
    neighbors inside `C`, unlike the bridge-suppression case where the
    degree-2 vertex's neighbors were on either side, so plain suppression
    just shrinks `C` further rather than fixing the parity/degree deficit
    at `v0`'s end — needs more thought).

    Once proved, both `minimal_ce_no_cut_vertex`'s `n_C = 1` branch (with
    `C := C_v`, `v0 := v0`, `w := w`) and `minimal_ce_bridgeless` (with
    `C := bridgeComponent G u v \ {u}`... or more directly `C := s1` itself
    with `v0 := ` the bridge's far endpoint `v`, `w := u`) reduce to a
    one-line application of this lemma — no separate suppression-graph
    or doubling code needed in either call site.
    Extracting the TwoAttachmentGadget from a pendant component by deleting port w. -/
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
        sorry -- chord_resolution_with_ep64, crossing case (internal endpoint = a)
      · rcases h_split b hb with hb_int | hb_ext
        · -- b ∈ w_int', a ∈ w_ext — crossing chord, symmetric to the case above
          sorry -- chord_resolution_with_ep64, crossing case (internal endpoint = b)
        · -- both a, b ∈ w_ext.support — chord lies entirely on the external path
          sorry -- chord_resolution_with_ep64, purely-external case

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
      sorry -- cubic-saturation / alternate-path construction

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
  obtain ⟨shift, ⟨k, hk, hshift⟩, w_ext, hw_ext_path, hw_ext_supp, hw_ext_len⟩ :=
    TwoAttachmentGadget.exists_external_path_of_forced_cycle_ext1_ext1
      G E h_min hP1 hQ1 h_int_nonempty

  -- 2. Match the length using the aligned lemma on w_ext
  obtain ⟨ℓ, ⟨w_int, hw_int_path, hw_int_supp, rfl⟩, h_pow⟩ :=
    exists_internal_path_length_matching_ext1_ext1
      G E h_min h_int_nonempty shift ⟨k, hk, hshift⟩ w_ext hw_ext_path hw_ext_supp hw_ext_len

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

lemma exists_smaller_side_of_two_cut {V : Type*} [Fintype V] [DecidableEq V]
    (S : Set V) (hS_card : Fintype.card ↥S = 2)
    (C : Set V) (hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S)
    (u1 u2 : V) (hu1_C : u1 ∈ C) (hu2_Sc : u2 ∉ S) (hu2_not_C : u2 ∉ C) :
    2 * Fintype.card ↥(C ∪ S) ≤ Fintype.card V + 2 ∨
    2 * Fintype.card ↥((Sᶜ \ C) ∪ S) ≤ Fintype.card V + 2 := by
  classical
  let D : Set V := Sᶜ \ C
  -- Sᶜ is partitioned into C and D
  have h_disj : Disjoint (C : Set V) D := by
    rw [Set.disjoint_iff]
    rintro x ⟨hxC, hxSc, hxnotC⟩
    exact hxnotC hxC

  have h_union : (C ∪ S) ∪ (D ∪ S) = Set.univ := by
    ext x
    simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_univ, iff_true]
    by_cases hxS : x ∈ S
    · exact Or.inl (Or.inr hxS)
    · by_cases hxC : x ∈ C
      · exact Or.inl (Or.inl hxC)
      · exact Or.inr (Or.inl ⟨hxS, hxC⟩)

  have h_inter : (C ∪ S) ∩ (D ∪ S) = S := by
    ext x
    simp only [Set.mem_inter_iff, Set.mem_union, Set.mem_diff, Set.mem_compl_iff]
    constructor
    · rintro ⟨hxC | hxS, hxD | hxS'⟩
      · exact False.elim (hxD.2 hxC)
      · exact hxS'
      · exact hxS
      · exact hxS
    · intro hxS
      exact ⟨Or.inr hxS, Or.inr hxS⟩

  have h_sum_cards : Fintype.card ↥(C ∪ S) + Fintype.card ↥(D ∪ S) = Fintype.card V + Fintype.card ↥S := by
    have h_card := Finset.card_union_add_card_inter (C ∪ S).toFinset (D ∪ S).toFinset
    have h_u : (C ∪ S).toFinset ∪ (D ∪ S).toFinset = Finset.univ := by
      ext x
      simp only [Finset.mem_union, Set.mem_toFinset, Finset.mem_univ, iff_true]
      have hx : x ∈ (C ∪ S ∪ (D ∪ S)) := by rw [h_union]; exact Set.mem_univ x
      exact hx
    have h_i : (C ∪ S).toFinset ∩ (D ∪ S).toFinset = S.toFinset := by
      ext x
      simp only [Finset.mem_inter, Set.mem_toFinset]
      have hx_iff : x ∈ (C ∪ S) ∩ (D ∪ S) ↔ x ∈ S := by rw [h_inter]
      exact hx_iff
    rw [h_u, h_i] at h_card
    simp only [Finset.card_univ, Set.toFinset_card] at h_card
    omega

  rw [hS_card] at h_sum_cards

  -- Both C and D contain at least one vertex outside S (u1 and u2)
  have hu1_in_CS : u1 ∈ C ∪ S := Or.inl hu1_C
  have hu2_in_DS : u2 ∈ D ∪ S := Or.inl ⟨hu2_Sc, hu2_not_C⟩

  have hu1_not_DS : u1 ∉ D ∪ S := by
    rintro (⟨-, hu1_not_C⟩ | hu1_S)
    · exact hu1_not_C hu1_C
    · exact (hC_sub hu1_C) hu1_S

  have hu2_not_CS : u2 ∉ C ∪ S := by
    rintro (hu2_C | hu2_S)
    · exact hu2_not_C hu2_C
    · exact hu2_Sc hu2_S

  -- Thus |C ∪ S| + 1 ≤ |V| and |D ∪ S| + 1 ≤ |V|
  have h_CS_lt : Fintype.card ↥(C ∪ S) < Fintype.card V := by
    rw [← Set.toFinset_card, ← Finset.card_univ]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_univ_iff]
    intro h_all
    have hu2_mem : u2 ∈ (C ∪ S).toFinset := by
      rw [h_all]
      exact Finset.mem_univ u2
    rw [Set.mem_toFinset] at hu2_mem
    exact hu2_not_CS hu2_mem

  have h_DS_lt : Fintype.card ↥(D ∪ S) < Fintype.card V := by
    rw [← Set.toFinset_card, ← Finset.card_univ]
    refine Finset.card_lt_card ?_
    rw [Finset.ssubset_univ_iff]
    intro h_all
    have hu1_mem : u1 ∈ (D ∪ S).toFinset := by
      rw [h_all]
      exact Finset.mem_univ u1
    rw [Set.mem_toFinset] at hu1_mem
    exact hu1_not_DS hu1_mem

  have hCS_disj : Disjoint C S := by
    rw [Set.disjoint_iff]
    rintro x ⟨hxC, hxS⟩
    exact hC_sub hxC hxS

  have hDS_disj : Disjoint D S := by
    rw [Set.disjoint_iff]
    rintro x ⟨⟨hxSc, -⟩, hxS⟩
    exact hxSc hxS

  have h_CS_card : Fintype.card ↥(C ∪ S) = Fintype.card ↥C + 2 := by
    rw [← Set.toFinset_card, ← Set.toFinset_card]
    have h_u : (C ∪ S).toFinset = C.toFinset ∪ S.toFinset := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_union, Finset.mem_union]
    have h_disj_fin : Disjoint C.toFinset S.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx_C hx_S
      rw [Set.mem_toFinset] at hx_C hx_S
      exact hC_sub hx_C hx_S
    rw [h_u, Finset.card_union_of_disjoint h_disj_fin]
    rw [← Set.toFinset_card] at hS_card
    rw [hS_card]

  have h_DS_card : Fintype.card ↥(D ∪ S) = Fintype.card ↥D + 2 := by
    rw [← Set.toFinset_card, ← Set.toFinset_card]
    have h_u : (D ∪ S).toFinset = D.toFinset ∪ S.toFinset := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_union, Finset.mem_union]
    have h_disj_fin : Disjoint D.toFinset S.toFinset := by
      rw [Finset.disjoint_left]
      intro x hx_D hx_S
      rw [Set.mem_toFinset] at hx_D hx_S
      exact hx_D.1 hx_S
    rw [h_u, Finset.card_union_of_disjoint h_disj_fin]
    rw [← Set.toFinset_card] at hS_card
    rw [hS_card]

  have h_CD_card : Fintype.card ↥C + Fintype.card ↥D = Fintype.card ↥(Sᶜ : Set V) := by
    rw [← Set.toFinset_card, ← Set.toFinset_card, ← Set.toFinset_card]
    have h_u : (Sᶜ : Set V).toFinset = C.toFinset ∪ D.toFinset := by
      ext x
      simp only [Set.mem_toFinset, Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Finset.mem_union]
      constructor
      · intro hxSc
        by_cases hxC : x ∈ C
        · exact Or.inl hxC
        · exact Or.inr ⟨hxSc, hxC⟩
      · rintro (hxC | ⟨hxSc, -⟩)
        · exact hC_sub hxC
        · exact hxSc
    have h_disj_fin : Disjoint C.toFinset D.toFinset := by
      rw [Finset.disjoint_left]
      intro x hxC hxD
      rw [Set.mem_toFinset] at hxC hxD
      exact hxD.2 hxC
    rw [h_u, Finset.card_union_of_disjoint h_disj_fin]

  have h_Sc_card : Fintype.card ↥(Sᶜ : Set V) = Fintype.card V - 2 := by
    have h := Fintype.card_compl_set S
    rw [h, hS_card]

  have h_sum : Fintype.card ↥C + Fintype.card ↥D = Fintype.card V - 2 := by
    rw [h_CD_card, h_Sc_card]

  have h_C_pos : 1 ≤ Fintype.card ↥C := Fintype.card_pos_iff.mpr ⟨⟨u1, hu1_C⟩⟩
  have h_D_pos : 1 ≤ Fintype.card ↥D := Fintype.card_pos_iff.mpr ⟨⟨u2, ⟨hu2_Sc, hu2_not_C⟩⟩⟩

  -- Express evenness via Nat.exists_eq_mul_left_of_dvd
  have h_even_ex : ∃ k, Fintype.card V = 2 * k := by
    refine exists_eq_mul_right_of_dvd ?_
    apply?

  rcases h_even_ex with ⟨k, hkV⟩

  have hV_ge4 : 4 ≤ Fintype.card V := by
    have h_ge : 2 ≤ Fintype.card ↥C + Fintype.card ↥D := by omega
    have h_sub_ge : 2 ≤ Fintype.card V - 2 := by rwa [h_sum] at h_ge
    omega

  have h_sum_no_sub : Fintype.card ↥C + Fintype.card ↥D + 2 = Fintype.card V := by
    omega


  by_cases hC_le : 2 * Fintype.card ↥(C ∪ S) ≤ Fintype.card V
  · exact Or.inl hC_le
  · apply Or.inr
    rw [h_CS_card] at hC_le
    rw [h_DS_card]
    omega

TODO: this needs refactoring!
1200 lines theorem is way too much
theorem exists_gadget_of_cut ... := by
  -- 1. Identify cut vertices p, q and side C
  obtain ⟨p, q, hpq, hS⟩ := ...

  -- 2. Classify degrees (Phase 1)
  by_cases h_deg2 : (G.induce (C ∪ S)).degree p = 2
  · -- Side C has degrees (2, 2)
    have h_sides := exists_smaller_side_of_two_cut ...
    rcases h_sides with h_small_C | h_small_D
    · -- C is small: construct gadget directly
      let E := make_two_attachment_gadget C p q ... h_small_C
      exact two_attachment_gadget_impossible G h_min E ...
    · -- D is small: D has degrees (1, 1), apply 1-attachment pendant / smaller-cut reduction
      exact impossible_degree_one_side D ... h_small_D

  · -- Side C has degrees (1, 1) -> side D has degrees (2, 2)
    have h_deg2_D := degree_two_of_complement C ...
    have h_sides := exists_smaller_side_of_two_cut ...
    rcases h_sides with h_small_C | h_small_D
    · -- C is small: C has degrees (1, 1), apply 1-attachment pendant reduction
      exact impossible_degree_one_side C ... h_small_C
    · -- D is small: construct gadget directly on D
      let E := make_two_attachment_gadget (Sᶜ \ C) p q ... h_small_D
      exact two_attachment_gadget_impossible G h_min E ...

/-- Theorem: Any minimal cubic counterexample G with a 2-cut admits a TwoAttachmentGadget. -/
theorem exists_gadget_of_cut [Nonempty V]
    (h_min : IsCubicMinimalCounterExample G)
    (S : Set V) [Fintype S] [DecidablePred (· ∈ S)]
    (hS_card : Fintype.card S ≤ 2)
    (h_disc : ¬(G.induce Sᶜ).Preconnected) :
    ∃ E : TwoAttachmentGadget G, (E.s \ {E.p, E.q}).Nonempty := by
  have h_no_cut_vertex := minimal_ce_no_cut_vertex G h_min
  have h_conn : G.Connected := minimal_counterexample_connected G h_min
  have h_cubic : ∀ v : V, G.degree v = 3 := by
    intro v
    convert h_min.right v

  -- STEP 1: Rule out cut sizes |S| = 0 and |S| = 1
  have hS_card_eq : Fintype.card ↥S = 2 := by
    by_contra h_ne
    have h_lt : Fintype.card ↥S < 2 := by omega
    interval_cases h : (Fintype.card ↥S)
    · have : IsEmpty ↥S := Fintype.card_eq_zero_iff.mp h
      have h_empty : S = ∅ := Set.eq_empty_of_isEmpty S
      have h_univ : (Sᶜ : Set V) = Set.univ := by rw [h_empty, Set.compl_empty]
      rw [h_univ] at h_disc
      apply h_disc
      intro ⟨x, _⟩ ⟨y, _⟩
      obtain ⟨walk⟩ := h_conn.preconnected x y
      refine Nonempty.intro ?_
      let f : G →g (G.induce (Set.univ : Set V)) := {
        toFun := fun v => ⟨v, Set.mem_univ v⟩
        map_rel' := by intro a b hab; exact hab
      }
      exact walk.map f
    · obtain ⟨⟨v, hv_S⟩, hv_uniq⟩ := Fintype.card_eq_one_iff.mp h
      have hS_eq : S = {v} := by
        ext z
        simp only [Set.mem_singleton_iff]
        constructor
        · intro hz
          have hz_eq := hv_uniq ⟨z, hz⟩
          exact congrArg Subtype.val hz_eq
        · rintro rfl
          exact hv_S
      rw [hS_eq] at h_disc
      exact h_disc (h_no_cut_vertex v)

  -- STEP 2: Extract distinct ports p, q ∈ S
  obtain ⟨p_sub, q_sub, hpq_sub_ne⟩ : ∃ p q : ↥S, p ≠ q := by
    have : 1 < Fintype.card ↥S := by rw [hS_card_eq]; omega
    exact Fintype.one_lt_card_iff.mp this

  let p : V := p_sub.1
  let q : V := q_sub.1
  have hp_S : p ∈ S := p_sub.2
  have hq_S : q ∈ S := q_sub.2
  have hpq_ne : p ≠ q := fun h => hpq_sub_ne (Subtype.ext h)

  have hS_eq : S = {p, q} := by
    ext z
    constructor
    · intro hz
      by_contra hz_not
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hz_not
      obtain ⟨hz_p, hz_q⟩ := hz_not
      let z_sub : ↥S := ⟨z, hz⟩
      have h_zp : z_sub ≠ p_sub := fun h => hz_p (congrArg Subtype.val h)
      have h_zq : z_sub ≠ q_sub := fun h => hz_q (congrArg Subtype.val h)
      have h_card_3 : ({p_sub, q_sub, z_sub} : Finset ↥S).card = 3 := by
        rw [Finset.card_insert_of_notMem, Finset.card_insert_of_notMem, Finset.card_singleton]
        · simp only [Finset.mem_singleton]; tauto
        · simp only [Finset.mem_insert, Finset.mem_singleton]; tauto
      have h_le := Finset.card_le_univ ({p_sub, q_sub, z_sub} : Finset ↥S)
      rw [h_card_3, hS_card_eq] at h_le
      omega
    · rintro (rfl | rfl)
      · exact hp_S
      · exact hq_S

  -- STEP 3: Isolate connected component C in G[Sᶜ]
  obtain ⟨⟨u1, hu1_Sc⟩, ⟨u2, hu2_Sc⟩, h_not_reach⟩ :
      ∃ u1 u2 : ↥(Sᶜ : Set V), ¬ (G.induce (Sᶜ : Set V)).Reachable u1 u2 := by
    by_contra h_all
    push Not at h_all
    exact h_disc (fun x y => h_all x y)

  let C_sub : Set ↥(Sᶜ : Set V) := {w | (G.induce (Sᶜ : Set V)).Reachable ⟨u1, hu1_Sc⟩ w}
  let C : Set V := {x | ∃ (hx : x ∈ Sᶜ), (⟨x, hx⟩ : ↥(Sᶜ : Set V)) ∈ C_sub}

  have hu1_in_C : u1 ∈ C := ⟨hu1_Sc, SimpleGraph.Reachable.refl _⟩
  have hu2_notin_C : u2 ∉ C := by
    rintro ⟨hu2', h_reach⟩
    exact h_not_reach h_reach

  have h_sealed_C : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ∉ C → z ∈ S := by
    intro w ⟨hw_Sc, hw_reach⟩ z h_adj hz_not_C
    by_contra hz_not_S
    have hz_Sc : z ∈ (Sᶜ : Set V) := hz_not_S
    have h_adj_sub : (G.induce (Sᶜ : Set V)).Adj ⟨w, hw_Sc⟩ ⟨z, hz_Sc⟩ := h_adj
    have hz_reach := hw_reach.trans h_adj_sub.reachable
    exact hz_not_C ⟨hz_Sc, hz_reach⟩

  have hC_sub : ∀ ⦃x : V⦄, x ∈ C → x ∉ S := fun _ hx => hx.1

  --have hS_card_canonical : @Fintype.card S (Subtype.fintype _) = 2 := by
  --  rw [fintype_card_eq inferInstance _]
  --  exact hS_card_eq

  -- because G is cubic, the sum of all degrees is 3|V| = 2|E|
  have hV_even : Fintype.card V % 2 = 0 := by
    have h_sum := G.sum_degrees_eq_twice_card_edges

    have h_deg_eq : ∀ v : V, G.degree v = @SimpleGraph.degree V G v (Subtype.fintype _) := by
      intro v
      change (G.neighborFinset v).card = (@SimpleGraph.neighborFinset V G v (Subtype.fintype _)).card
      congr 1
      ext w
      rw [SimpleGraph.mem_neighborFinset, SimpleGraph.mem_neighborFinset]

    have h3 : (∑ v : V, @SimpleGraph.degree V G v (Subtype.fintype _)) = 3 * Fintype.card V := by
      calc
        (∑ v : V, @SimpleGraph.degree V G v (Subtype.fintype _))
          = ∑ v : V, G.degree v := Finset.sum_congr rfl (fun v _ => (h_deg_eq v).symm)
        _ = ∑ _v : V, 3 := Finset.sum_congr rfl (fun v _ => h_cubic v)
        _ = 3 * Fintype.card V := by
          simp only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_comm]
          rfl

    have h_eq : 3 * Fintype.card V = 2 * G.edgeFinset.card := h3.symm.trans h_sum
    omega

  let fintypeS_old : Fintype S := inferInstance

  let fintypeS_canonical : Fintype S :=
    @Subtype.fintype V (fun x : V => x ∈ S)
      (fun x => Classical.propDecidable (x ∈ S))
      (inferInstance : Fintype V)

  have hS_card_canonical :
      @Fintype.card S fintypeS_canonical = 2 := by
    calc
      @Fintype.card S fintypeS_canonical =
          @Fintype.card S fintypeS_old := by
        exact
          @Fintype.card_congr S S
            fintypeS_canonical fintypeS_old
            (Equiv.refl S)
      _ = 2 := hS_card_eq

  have h_small_choices :=
    exists_smaller_side_of_two_cut
      S hS_card_canonical C hC_sub
      u1 u2 hu1_in_C hu2_Sc hu2_notin_C

  -- STEP 4: Define carrier s := C ∪ S
  let s : Set V := C ∪ S

  classical
  have : Fintype s := Subtype.fintype _
  have (v : s) : Fintype ((G.induce s).neighborSet v) := Subtype.fintype _
  have : Fintype C := Subtype.fintype _
  have (v : C) : Fintype ((G.induce C).neighborSet v) := Subtype.fintype _

  have hp_mem : p ∈ s := Set.mem_union_right C hp_S
  have hq_mem : q ∈ s := Set.mem_union_right C hq_S

  have h_deg_rest_all : ∀ v : s, (v : V) ≠ p → (v : V) ≠ q → (G.induce s).degree v = 3 := by
    intro ⟨v, hv_s⟩ hv_ne_p hv_ne_q
    have hv_C : v ∈ C := by
      rcases hv_s with hv_C | hv_S
      · exact hv_C
      · rw [hS_eq] at hv_S
        rcases hv_S with (rfl | rfl)
        · exact False.elim (hv_ne_p rfl)
        · exact False.elim (hv_ne_q rfl)
    have h_adj_sub : ∀ w : V, G.Adj v w → w ∈ s := by
      intro w hw
      by_cases hw_C : w ∈ C
      · exact Set.mem_union_left S hw_C
      · have hw_S := h_sealed_C v hv_C w hw hw_C
        exact Set.mem_union_right C hw_S
    have h_le : G.degree v ≤ (G.induce s).degree ⟨v, hv_s⟩ := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective (fun ⟨w, hw⟩ => ⟨⟨w, h_adj_sub w hw⟩, hw⟩) ?_
      rintro ⟨w1, hw1⟩ ⟨w2, hw2⟩ h_eq
      obtain rfl : w1 = w2 := congrArg (Subtype.val ∘ Subtype.val) h_eq
      rfl
    have h_ge : (G.induce s).degree ⟨v, hv_s⟩ ≤ G.degree v := by
      rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
      refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
      rintro ⟨⟨w1, hw1⟩, hadj1⟩ ⟨⟨w2, hw2⟩, hadj2⟩ h_eq
      obtain rfl : w1 = w2 := congrArg Subtype.val h_eq
      rfl
    have h_eq : (G.induce s).degree ⟨v, hv_s⟩ = G.degree v := le_antisymm h_ge h_le
    rw [h_eq, h_cubic v]

  have port_degree_ne_three : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∀ (hx : x ∈ s), (G.induce s).degree ⟨x, hx⟩ ≠ 3 := by
    intro x y hx_S hy_S hxy hx h_deg3
    let emb : (G.induce s).neighborSet ⟨x, hx⟩ ↪ G.neighborSet x :=
      ⟨fun w => ⟨w.1.1, w.2⟩, by
        rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
        have huv : u = v := congrArg Subtype.val h
        ext; exact huv⟩
    have h_card_s : Fintype.card ((G.induce s).neighborSet ⟨x, hx⟩) = 3 := by
      rwa [SimpleGraph.card_neighborSet_eq_degree]
    have h_card_G : Fintype.card (G.neighborSet x) = 3 := by
      rw [SimpleGraph.card_neighborSet_eq_degree, h_cubic x]
    have h_bij : Function.Bijective ⇑emb :=
      (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, by rw [h_card_s, h_card_G]⟩
    have h_all_in_s : ∀ w : V, G.Adj x w → w ∈ s := by
      intro w hadj
      obtain ⟨⟨⟨v, hv⟩, hv_adj⟩, heq⟩ := h_bij.surjective ⟨w, hadj⟩
      have : v = w := congrArg Subtype.val heq
      subst this; exact hv
    let D : Set V := Sᶜ \ C
    have h_no_adj_D : ∀ w ∈ D, ¬ G.Adj w x := by
      intro w hw hadj
      have hw_s := h_all_in_s w hadj.symm
      rcases hw_s with (hw_C | hw_S)
      · exact hw.2 hw_C
      · exact hw.1 hw_S
    have h_closed_in_D : ∀ w ∈ D, ∀ z : V, z ≠ y → G.Adj w z → z ∈ D := by
      intro w hw z hz_ne_y hadj
      by_contra hz_not_D
      by_cases hz_S : z ∈ S
      · rw [hS_eq] at hz_S hx_S hy_S
        have hz_eq_x : z = x := by
          rcases hz_S with (rfl | rfl) <;> rcases hy_S with (rfl | rfl) <;> rcases hx_S with (rfl | rfl)
          all_goals first | contradiction | rfl
        subst hz_eq_x; exact h_no_adj_D w hw hadj
      · have hz_Sc : z ∈ Sᶜ := hz_S
        have hz_C : z ∈ C := by
          by_contra h_not_C; exact hz_not_D ⟨hz_Sc, h_not_C⟩
        have hw_Sc : w ∈ Sᶜ := hw.1
        have hw_in_C : w ∈ C := by
          by_contra hw_not_C
          exact hw_Sc (h_sealed_C z hz_C w hadj.symm hw_not_C)
        exact hw.2 hw_in_C
    have h_D_nonempty : (D : Set V).Nonempty := by
      rw [SimpleGraph.Preconnected] at h_disc
      push Not at h_disc
      obtain ⟨a, b, hab_not_reach⟩ := h_disc
      by_cases ha_C : a.1 ∈ C
      · refine ⟨b.1, ⟨b.2, ?_⟩⟩
        intro hb_C
        rcases ha_C with ⟨ha_Sc, ha_Csub⟩
        rcases hb_C with ⟨hb_Sc, hb_Csub⟩
        have ha_in : a ∈ C_sub := by convert ha_Csub
        have hb_in : b ∈ C_sub := by convert hb_Csub
        have hab_reach : (G.induce (Sᶜ : Set V)).Reachable a b := ha_in.symm.trans hb_in
        exact hab_not_reach hab_reach
      · exact ⟨a.1, ⟨a.2, ha_C⟩⟩
    obtain ⟨u2_witness, hu2_witness_D⟩ := h_D_nonempty
    have hu2_ne_y : u2_witness ≠ y := fun h => hu2_witness_D.1 (by subst h; exact hy_S)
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
        (G.induce ({y}ᶜ : Set V)).Reachable ⟨u2_witness, hu2_ne_y⟩ v → v.1 ∈ D := by
      rintro ⟨v, hv_ne⟩ ⟨p_walk⟩
      exact h_walk_in_D ⟨u2_witness, hu2_ne_y⟩ ⟨v, hv_ne⟩ p_walk hu2_witness_D
    have hx_ne_y : (x : V) ≠ y := hxy
    have hx_not_D : x ∉ D := fun hx_D => hx_D.1 hx_S
    have h_preconn : (G.induce ({y}ᶜ : Set V)).Preconnected := h_no_cut_vertex y
    have h_reach := h_preconn ⟨u2_witness, hu2_ne_y⟩ ⟨x, hx_ne_y⟩
    have hx_in_D : x ∈ D := h_reach_in_D ⟨x, hx_ne_y⟩ h_reach
    exact hx_not_D hx_in_D

  have port_has_neighbor_in_C : ∀ (x y : V) (hx_S : x ∈ S) (hy_S : y ∈ S), x ≠ y →
      ∃ w ∈ C, G.Adj x w := by
    intro x y hx_S hy_S hxy
    by_contra h_none
    push Not at h_none
    have h_closed : ∀ z ∈ C, ∀ v : V, v ≠ y → G.Adj z v → v ∈ C := by
      intro z hz v hv_ne_y hadj_zv
      by_contra hv_not_C
      have hv_S := h_sealed_C z hz v hadj_zv hv_not_C
      rw [hS_eq] at hv_S hx_S hy_S
      have hz_eq_x : v = x := by
        rcases hv_S with (rfl | rfl) <;> rcases hy_S with (rfl | rfl) <;> rcases hx_S with (rfl | rfl)
        all_goals first | contradiction | rfl
      subst hz_eq_x
      exact h_none z hz hadj_zv.symm
    have hu1_ne_y : u1 ≠ y := fun h => hu1_Sc (by subst h; exact hy_S)
    have h_walk : ∀ (a b : ↥({y}ᶜ : Set V)),
        (G.induce ({y}ᶜ : Set V)).Walk a b → a.1 ∈ C → b.1 ∈ C := by
      intro a b p_walk
      induction p_walk with
      | nil => intro ha; exact ha
      | @cons u v w hadj _ ih =>
        intro ha
        have hadj_G : G.Adj u.1 v.1 := hadj
        have hv_ne : v.1 ≠ y := v.2
        have hv_C : v.1 ∈ C := h_closed u.1 ha v.1 hv_ne hadj_G
        exact ih hv_C
    have hx_ne_y : x ≠ y := hxy
    have hx_not_C : x ∉ C := fun hx_C => hx_C.1 hx_S
    have h_preconn : (G.induce ({y}ᶜ : Set V)).Preconnected := h_no_cut_vertex y
    have h_reach := h_preconn ⟨u1, hu1_ne_y⟩ ⟨x, hx_ne_y⟩
    obtain ⟨p_walk⟩ := h_reach
    have hx_in_C : x ∈ C := h_walk ⟨u1, hu1_ne_y⟩ ⟨x, hx_ne_y⟩ p_walk hu1_in_C
    exact hx_not_C hx_in_C

  rcases h_small_choices with h_size_C | h_size_D
  · -- Case: C ∪ S is the smaller side
    by_cases hadj_pq : G.Adj p q
    · have h_deg_p_eq : (G.induce s).degree ⟨p, hp_mem⟩ = 2 := by
        have h_le_3 : (G.induce s).degree ⟨p, hp_mem⟩ ≤ 3 := by
          have h_le : (G.induce s).degree ⟨p, hp_mem⟩ ≤ G.degree p := by
            rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
            refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            obtain rfl : u = v := congrArg Subtype.val h; rfl
          rw [h_cubic p] at h_le; exact h_le
        have h_ne_3 := port_degree_ne_three p q hp_S hq_S hpq_ne hp_mem
        obtain ⟨w, hw_C, hpw_adj⟩ := port_has_neighbor_in_C p q hp_S hq_S hpq_ne
        have hw_s : w ∈ s := Set.mem_union_left S hw_C
        have hadj_pw : (G.induce s).Adj ⟨p, hp_mem⟩ ⟨w, hw_s⟩ := hpw_adj
        have hadj_pq_s : (G.induce s).Adj ⟨p, hp_mem⟩ ⟨q, hq_mem⟩ := hadj_pq
        have hw_ne_q : (⟨w, hw_s⟩ : s) ≠ ⟨q, hq_mem⟩ := by
          intro h
          have : w = q := congrArg Subtype.val h
          exact hw_C.1 (this ▸ hq_S)
        have h_ge_2 : 2 ≤ (G.induce s).degree ⟨p, hp_mem⟩ := by
          rw [← SimpleGraph.card_neighborSet_eq_degree]
          let bad : Finset ((G.induce s).neighborSet ⟨p, hp_mem⟩) :=
            {⟨⟨w, hw_s⟩, hadj_pw⟩, ⟨⟨q, hq_mem⟩, hadj_pq_s⟩}
          have h_card : bad.card = 2 := by
            apply Finset.card_pair
            intro h
            exact hw_ne_q (congrArg Subtype.val h)
          have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
          have h_le := Finset.card_le_card h_sub
          rwa [h_card, Finset.card_univ] at h_le
        omega

      have h_deg_q_eq : (G.induce s).degree ⟨q, hq_mem⟩ = 2 := by
        have h_le_3 : (G.induce s).degree ⟨q, hq_mem⟩ ≤ 3 := by
          have h_le : (G.induce s).degree ⟨q, hq_mem⟩ ≤ G.degree q := by
            rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
            refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            obtain rfl : u = v := congrArg Subtype.val h; rfl
          rw [h_cubic q] at h_le; exact h_le
        have h_ne_3 := port_degree_ne_three q p hq_S hp_S hpq_ne.symm hq_mem
        obtain ⟨w, hw_C, hqw_adj⟩ := port_has_neighbor_in_C q p hq_S hp_S hpq_ne.symm
        have hw_s : w ∈ s := Set.mem_union_left S hw_C
        have hadj_qw : (G.induce s).Adj ⟨q, hq_mem⟩ ⟨w, hw_s⟩ := hqw_adj
        have hadj_qp_s : (G.induce s).Adj ⟨q, hq_mem⟩ ⟨p, hp_mem⟩ := hadj_pq.symm
        have hw_ne_p : (⟨w, hw_s⟩ : s) ≠ ⟨p, hp_mem⟩ := by
          intro h
          have : w = p := congrArg Subtype.val h
          exact hw_C.1 (this ▸ hp_S)
        have h_ge_2 : 2 ≤ (G.induce s).degree ⟨q, hq_mem⟩ := by
          rw [← SimpleGraph.card_neighborSet_eq_degree]
          let bad : Finset ((G.induce s).neighborSet ⟨q, hq_mem⟩) :=
            {⟨⟨w, hw_s⟩, hadj_qw⟩, ⟨⟨p, hp_mem⟩, hadj_qp_s⟩}
          have h_card : bad.card = 2 := by
            apply Finset.card_pair
            intro h
            exact hw_ne_p (congrArg Subtype.val h)
          have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
          have h_le := Finset.card_le_card h_sub
          rwa [h_card, Finset.card_univ] at h_le
        omega

      have hu2_notin_s : u2 ∉ s := by
        intro hu2_s
        rcases hu2_s with hu2_C | hu2_S
        · exact hu2_notin_C hu2_C
        · exact hu2_Sc hu2_S

      have h_proper : s ≠ Set.univ := fun h => hu2_notin_s (h ▸ Set.mem_univ u2)

      have h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ (w : V), G.Adj v w → w ∈ s := by
        intro v hv_s hv_ne_p hv_ne_q w hw_adj
        have hv_C : v ∈ C := by
          rcases hv_s with hv_C | hv_S
          · exact hv_C
          · rw [hS_eq] at hv_S
            rcases hv_S with (rfl | rfl)
            · exact False.elim (hv_ne_p rfl)
            · exact False.elim (hv_ne_q rfl)
        by_cases hw_C : w ∈ C
        · exact Set.mem_union_left S hw_C
        · have hw_S := h_sealed_C v hv_C w hw_adj hw_C
          exact Set.mem_union_right C hw_S

      let gadget : TwoAttachmentGadget G := {
        s := s
        p := p
        q := q
        hp_mem := hp_mem
        hq_mem := hq_mem
        h_ne := hpq_ne
        h_proper := h_proper
        h_deg_p := by convert h_deg_p_eq
        h_deg_q := by convert h_deg_q_eq
        h_deg_rest := by
          intro v hv_ne_p hv_ne_q
          convert h_deg_rest_all v hv_ne_p hv_ne_q
        h_sealed := h_sealed
        h_size := by
          convert h_size_C using 2
          exact fintype_card_eq _ _
      }
      refine ⟨gadget, ?_⟩
      have hu1_s : u1 ∈ s := Set.mem_union_left S hu1_in_C
      have hu1_not_pq : u1 ∉ ({p, q} : Set V) := by
        rw [← hS_eq]; exact hu1_Sc
      exact ⟨u1, hu1_s, hu1_not_pq⟩

    · -- p not adjacent to q
      have h_deg_p_pos : 0 < (G.induce s).degree ⟨p, hp_mem⟩ := by
        obtain ⟨w, hw_C, hpw_adj⟩ := port_has_neighbor_in_C p q hp_S hq_S hpq_ne
        have hw_s : w ∈ s := Set.mem_union_left S hw_C
        have hadj : (G.induce s).Adj ⟨p, hp_mem⟩ ⟨w, hw_s⟩ := hpw_adj
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_s⟩, hadj⟩⟩

      have h_deg_q_pos : 0 < (G.induce s).degree ⟨q, hq_mem⟩ := by
        obtain ⟨w, hw_C, hqw_adj⟩ := port_has_neighbor_in_C q p hq_S hp_S hpq_ne.symm
        have hw_s : w ∈ s := Set.mem_union_left S hw_C
        have hadj : (G.induce s).Adj ⟨q, hq_mem⟩ ⟨w, hw_s⟩ := hqw_adj
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_s⟩, hadj⟩⟩

      have h_deg_p_le3 : (G.induce s).degree ⟨p, hp_mem⟩ ≤ 3 := by
        have h_le : (G.induce s).degree ⟨p, hp_mem⟩ ≤ G.degree p := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
          rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
          obtain rfl : u = v := congrArg Subtype.val h; rfl
        rw [h_cubic p] at h_le; exact h_le

      have h_deg_q_le3 : (G.induce s).degree ⟨q, hq_mem⟩ ≤ 3 := by
        have h_le : (G.induce s).degree ⟨q, hq_mem⟩ ≤ G.degree q := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
          rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
          obtain rfl : u = v := congrArg Subtype.val h; rfl
        rw [h_cubic q] at h_le; exact h_le

      have h_deg_p_ne3 := port_degree_ne_three p q hp_S hq_S hpq_ne hp_mem
      have h_deg_q_ne3 := port_degree_ne_three q p hq_S hp_S hpq_ne.symm hq_mem

      by_cases h_both_two : (G.induce s).degree ⟨p, hp_mem⟩ = 2 ∧ (G.induce s).degree ⟨q, hq_mem⟩ = 2
      · obtain ⟨h_deg_p_eq, h_deg_q_eq⟩ := h_both_two
        have hu2_notin_s : u2 ∉ s := by
          intro hu2_s
          rcases hu2_s with hu2_C | hu2_S
          · exact hu2_notin_C hu2_C
          · exact hu2_Sc hu2_S
        have h_proper : s ≠ Set.univ := fun h => hu2_notin_s (h ▸ Set.mem_univ u2)
        have h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ (w : V), G.Adj v w → w ∈ s := by
          intro v hv_s hv_ne_p hv_ne_q w hw_adj
          have hv_C : v ∈ C := by
            rcases hv_s with hv_C | hv_S
            · exact hv_C
            · rw [hS_eq] at hv_S
              rcases hv_S with (rfl | rfl)
              · exact False.elim (hv_ne_p rfl)
              · exact False.elim (hv_ne_q rfl)
          by_cases hw_C : w ∈ C
          · exact Set.mem_union_left S hw_C
          · have hw_S := h_sealed_C v hv_C w hw_adj hw_C
            exact Set.mem_union_right C hw_S

        let gadget : TwoAttachmentGadget G := {
          s := s
          p := p
          q := q
          hp_mem := hp_mem
          hq_mem := hq_mem
          h_ne := hpq_ne
          h_proper := h_proper
          h_deg_p := by convert h_deg_p_eq
          h_deg_q := by convert h_deg_q_eq
          h_deg_rest := by
            intro v hv_ne_p hv_ne_q
            convert h_deg_rest_all v hv_ne_p hv_ne_q
          h_sealed := h_sealed
          h_size := by
            convert h_size_C using 2
            exact fintype_card_eq _ _
        }
        refine ⟨gadget, ?_⟩
        have hu1_s : u1 ∈ s := Set.mem_union_left S hu1_in_C
        have hu1_not_pq : u1 ∉ ({p, q} : Set V) := by
          rw [← hS_eq]; exact hu1_Sc
        exact ⟨u1, hu1_s, hu1_not_pq⟩

      · push Not at h_both_two
        have hp_cases : (G.induce s).degree ⟨p, hp_mem⟩ = 1 ∨ (G.induce s).degree ⟨p, hp_mem⟩ = 2 := by omega
        have hq_cases : (G.induce s).degree ⟨q, hq_mem⟩ = 1 ∨ (G.induce s).degree ⟨q, hq_mem⟩ = 2 := by omega

        rcases hp_cases with hp1 | hp2
        · rcases hq_cases with hq1 | hq2
          · -- Deg p = 1 and Deg q = 1 in C: complement Cᶜ has internal degree 2 at both ports
            classical
            have : Fintype (Cᶜ : Set V) := Subtype.fintype _
            have (v : (Cᶜ : Set V)) : Fintype ((G.induce (Cᶜ : Set V)).neighborSet v) := Subtype.fintype _

            have hp_Ccomp : p ∈ (Cᶜ : Set V) := fun hp_C => (hC_sub hp_C) hp_S
            have hq_Ccomp : q ∈ (Cᶜ : Set V) := fun hq_C => (hC_sub hq_C) hq_S

            have h_proper_comp : (Cᶜ : Set V) ≠ Set.univ := by
              intro h_univ
              have hu1_univ : u1 ∈ (Set.univ : Set V) := Set.mem_univ u1
              rw [← h_univ] at hu1_univ
              exact hu1_univ hu1_in_C

            have h_sealed_Ccomp : ∀ v ∈ (Cᶜ : Set V), v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ (Cᶜ : Set V) := by
              intro v hv_comp hv_ne_p hv_ne_q w hw_adj hw_C
              have hv_S := h_sealed_C w hw_C v hw_adj.symm hv_comp
              have hv_pq : v = p ∨ v = q := by
                have h := hv_S
                rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
              rcases hv_pq with h_eq_p | h_eq_q
              · exact hv_ne_p h_eq_p
              · exact hv_ne_q h_eq_q

            have h_deg_rest_Ccomp : ∀ v : (Cᶜ : Set V), (v : V) ≠ p → (v : V) ≠ q → (G.induce (Cᶜ : Set V)).degree v = 3 := by
              intro ⟨v, hv_comp⟩ hv_ne_p hv_ne_q
              have h_all : ∀ z, G.Adj v z → z ∈ (Cᶜ : Set V) := h_sealed_Ccomp v hv_comp hv_ne_p hv_ne_q
              have h_eq : (G.induce (Cᶜ : Set V)).degree ⟨v, hv_comp⟩ = G.degree v := by
                rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
                apply Fintype.card_congr
                exact {
                  toFun := fun a => ⟨a.1.1, a.2⟩
                  invFun := fun a => ⟨⟨a.1, h_all a.1 a.2⟩, a.2⟩
                  left_inv := by intro _; ext; rfl
                  right_inv := by intro _; ext; rfl
                }
              rw [h_eq, h_cubic v]

            have e_in_C : ∀ (x : V) (hx_S : x ∈ S) (hx_mem : x ∈ s),
                {a : G.neighborSet x // (a : V) ∈ C} ≃ (G.induce s).neighborSet ⟨x, hx_mem⟩ := by
              intro x hx_S hx_mem
              refine {
                toFun := fun ⟨⟨a, ha_adj⟩, ha_C⟩ => ⟨⟨a, Set.mem_union_left S ha_C⟩, ha_adj⟩
                invFun := fun ⟨⟨a, ha_s_mem⟩, ha_adj⟩ => ⟨⟨a, ha_adj⟩, ?_⟩
                left_inv := by intro _; ext; rfl
                right_inv := by intro _; ext; rfl
              }
              have ha_or : a ∈ C ∨ a ∈ S := ha_s_mem
              rcases ha_or with ha_C | ha_S
              · exact ha_C
              · exfalso
                have h_adj : G.Adj x a := ha_adj
                have hx_pq : x = p ∨ x = q := by
                  have h := hx_S
                  rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
                have ha_pq : a = p ∨ a = q := by
                  have h := ha_S
                  rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
                rcases hx_pq with hxp | hxq <;> rcases ha_pq with hap | haq
                · rw [hxp, hap] at h_adj; exact G.irrefl h_adj
                · rw [hxp, haq] at h_adj; exact hadj_pq h_adj
                · rw [hxq, hap] at h_adj; exact hadj_pq h_adj.symm
                · rw [hxq, haq] at h_adj; exact G.irrefl h_adj

            have e_out_C : ∀ (x : V) (hx_comp : x ∈ (Cᶜ : Set V)),
                {a : G.neighborSet x // (a : V) ∉ C} ≃ (G.induce (Cᶜ : Set V)).neighborSet ⟨x, hx_comp⟩ := by
              intro x hx_comp
              refine {
                toFun := fun ⟨⟨a, ha_adj⟩, ha_not_C⟩ => ⟨⟨a, ha_not_C⟩, ha_adj⟩
                invFun := fun ⟨⟨a, ha_comp⟩, ha_adj⟩ => ⟨⟨a, ha_adj⟩, ha_comp⟩
                left_inv := by intro _; ext; rfl
                right_inv := by intro _; ext; rfl
              }

            have h_deg_p_Ccomp : (G.induce (Cᶜ : Set V)).degree ⟨p, hp_Ccomp⟩ = 2 := by
              have e_split_p :
                  {a : G.neighborSet p // (a : V) ∈ C} ⊕
                  {a : G.neighborSet p // (a : V) ∉ C} ≃ G.neighborSet p :=
                Equiv.sumCompl (fun (a : G.neighborSet p) => (a : V) ∈ C)
              have h_sum := Fintype.card_congr e_split_p
              rw [Fintype.card_sum] at h_sum
              rw [Fintype.card_congr (e_in_C p hp_S hp_mem)] at h_sum
              rw [Fintype.card_congr (e_out_C p hp_Ccomp)] at h_sum
              simp_rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
              rw [hp1, h_cubic p] at h_sum
              omega

            have h_deg_q_Ccomp : (G.induce (Cᶜ : Set V)).degree ⟨q, hq_Ccomp⟩ = 2 := by
              have e_split_q :
                  {a : G.neighborSet q // (a : V) ∈ C} ⊕
                  {a : G.neighborSet q // (a : V) ∉ C} ≃ G.neighborSet q :=
                Equiv.sumCompl (fun (a : G.neighborSet q) => (a : V) ∈ C)
              have h_sum := Fintype.card_congr e_split_q
              rw [Fintype.card_sum] at h_sum
              rw [Fintype.card_congr (e_in_C q hq_S hq_mem)] at h_sum
              rw [Fintype.card_congr (e_out_C q hq_Ccomp)] at h_sum
              simp_rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
              rw [hq1, h_cubic q] at h_sum
              omega

            have h_size_Ccomp : 2 * Fintype.card ↥(Cᶜ : Set V) ≤ Fintype.card V + 2 := by
              have h_part : Fintype.card ↥(Cᶜ : Set V) = Fintype.card V - Fintype.card ↥C := by
                classical
                rw [← Set.toFinset_card, ← Set.toFinset_card]
                have : (Cᶜ : Set V).toFinset = C.toFinsetᶜ := Set.toFinset_compl C
                rw [this, Finset.card_compl]
              have hC_pos : 1 ≤ Fintype.card ↥C :=
                Fintype.card_pos_iff.mpr ⟨⟨u1, hu1_in_C⟩⟩
              omega

            let gadget_comp : TwoAttachmentGadget G := {
              s := Cᶜ
              p := p
              q := q
              hp_mem := hp_Ccomp
              hq_mem := hq_Ccomp
              h_ne := hpq_ne
              h_proper := h_proper_comp
              h_deg_p := by convert h_deg_p_Ccomp
              h_deg_q := by convert h_deg_q_Ccomp
              h_deg_rest := by
                intro v hv_ne_p hv_ne_q
                convert h_deg_rest_Ccomp v hv_ne_p hv_ne_q
              h_sealed := h_sealed_Ccomp
              h_size := by
                convert h_size_Ccomp using 2
                exact fintype_card_eq _ _
            }
            refine ⟨gadget_comp, ?_⟩
            have hu2_not_pq : u2 ∉ ({p, q} : Set V) := by
              rw [← hS_eq]
              exact hu2_Sc
            exact ⟨u2, ⟨hu2_notin_C, hu2_not_pq⟩⟩

          · -- Deg p = 1, Deg q = 2: cut-shift on p
            exact cut_shift_gadget G h_min S p q hp_S hq_S hpq_ne hS_eq hadj_pq
              C hC_sub h_sealed_C s rfl hp_mem hq_mem hp1 hq2

        · -- Deg p = 2, so Deg q must be 1: cut-shift on q with reversed ports
          have hq1 : (G.induce s).degree ⟨q, hq_mem⟩ = 1 := by
            rcases hq_cases with hq1 | hq2
            · exact hq1
            · exact False.elim (h_both_two hp2 hq2)
          have hS_rev : S = {q, p} := by rw [hS_eq]; exact Set.pair_comm p q
          exact cut_shift_gadget G h_min S q p hq_S hp_S hpq_ne.symm hS_rev
            (fun hadj => hadj_pq hadj.symm)
            C hC_sub h_sealed_C s rfl hq_mem hp_mem hq1 hp2

  · -- Case: (Sᶜ \ C) ∪ S is the smaller side.
    -- Re-run the identical argument on the complement component D.
    let D : Set V := Sᶜ \ C
    have hD_sub : ∀ ⦃x : V⦄, x ∈ D → x ∉ S := fun _ hx => hx.1
    have h_sealed_D : ∀ w ∈ D, ∀ z : V, G.Adj w z → z ∉ D → z ∈ S := by
      intro w hw z hadj hz_not_D
      by_contra hz_not_S
      have hz_Sc : z ∈ Sᶜ := hz_not_S
      have hz_C : z ∈ C := by
        by_contra hz_not_C
        exact hz_not_D ⟨hz_Sc, hz_not_C⟩
      exact hw.2 (h_sealed_C z hz_C w hadj.symm hw.2)

    have hu2_in_D : u2 ∈ D := ⟨hu2_Sc, hu2_notin_C⟩
    have hu1_notin_D : u1 ∉ D := fun h => h.2 hu1_in_C

    let sD : Set V := D ∪ S
    have hp_mem_D : p ∈ sD := Set.mem_union_right D hp_S
    have hq_mem_D : q ∈ sD := Set.mem_union_right D hq_S

    have hu1_notin_sD : u1 ∉ sD := by
      intro h
      rcases h with h_D | h_S
      · exact hu1_notin_D h_D
      · exact hu1_Sc h_S
    have h_proper_D : sD ≠ Set.univ := fun h => hu1_notin_sD (h ▸ Set.mem_univ u1)

    have h_deg_rest_all_D : ∀ v : sD, (v : V) ≠ p → (v : V) ≠ q → (G.induce sD).degree v = 3 := by
      intro ⟨v, hv_s⟩ hv_ne_p hv_ne_q
      have hv_D : v ∈ D := by
        rcases hv_s with hv_D | hv_S
        · exact hv_D
        · rw [hS_eq] at hv_S
          rcases hv_S with (rfl | rfl)
          · exact False.elim (hv_ne_p rfl)
          · exact False.elim (hv_ne_q rfl)
      have h_adj_sub : ∀ w : V, G.Adj v w → w ∈ sD := by
        intro w hw
        by_cases hw_D : w ∈ D
        · exact Set.mem_union_left S hw_D
        · have hw_S := h_sealed_D v hv_D w hw hw_D
          exact Set.mem_union_right D hw_S
      have h_le : G.degree v ≤ (G.induce sD).degree ⟨v, hv_s⟩ := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun ⟨w, hw⟩ => ⟨⟨w, h_adj_sub w hw⟩, hw⟩) ?_
        rintro ⟨w1, hw1⟩ ⟨w2, hw2⟩ h_eq
        obtain rfl : w1 = w2 := congrArg (Subtype.val ∘ Subtype.val) h_eq
        rfl
      have h_ge : (G.induce sD).degree ⟨v, hv_s⟩ ≤ G.degree v := by
        rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
        refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
        rintro ⟨⟨w1, hw1⟩, hadj1⟩ ⟨⟨w2, hw2⟩, hadj2⟩ h_eq
        obtain rfl : w1 = w2 := congrArg Subtype.val h_eq
        rfl
      have h_eq : (G.induce sD).degree ⟨v, hv_s⟩ = G.degree v := le_antisymm h_ge h_le
      rw [h_eq, h_cubic v]

    have h_sealed_sD : ∀ v ∈ sD, v ≠ p → v ≠ q → ∀ (w : V), G.Adj v w → w ∈ sD := by
      intro v hv_s hv_ne_p hv_ne_q w hw_adj
      have hv_D : v ∈ D := by
        rcases hv_s with hv_D | hv_S
        · exact hv_D
        · rw [hS_eq] at hv_S
          rcases hv_S with (rfl | rfl)
          · exact False.elim (hv_ne_p rfl)
          · exact False.elim (hv_ne_q rfl)
      by_cases hw_D : w ∈ D
      · exact Set.mem_union_left S hw_D
      · have hw_S := h_sealed_D v hv_D w hw_adj hw_D
        exact Set.mem_union_right D hw_S

    by_cases hadj_pq : G.Adj p q
    · have h_deg_p_eq : (G.induce sD).degree ⟨p, hp_mem_D⟩ = 2 := by
        have hadj_pq_s : (G.induce sD).Adj ⟨p, hp_mem_D⟩ ⟨q, hq_mem_D⟩ := hadj_pq
        obtain ⟨w, hw_D, hpw_adj⟩ : ∃ w ∈ D, G.Adj p w := by
          by_contra h_none
          push Not at h_none
          have h_all : ∀ z ∈ D, ∀ v : V, v ≠ q → G.Adj z v → v ∈ D := by
            intro z hz v hv_ne_q hadj_zv
            by_contra hv_not_D
            have hv_S := h_sealed_D z hz v hadj_zv hv_not_D
            rw [hS_eq] at hv_S
            rcases hv_S with rfl | rfl
            · exact h_none z hz hadj_zv.symm
            · exact hv_ne_q rfl
          have hu2_ne_q : u2 ≠ q := fun h => hu2_Sc (by subst h; exact hq_S)
          have h_preconn := h_no_cut_vertex q
          have h_reach := h_preconn ⟨u2, hu2_ne_q⟩ ⟨p, hpq_ne⟩
          obtain ⟨p_walk⟩ := h_reach
          have hp_in_D : p ∈ D := by
            have h_walk : ∀ (a b : ↥({q}ᶜ : Set V)), (G.induce ({q}ᶜ : Set V)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
              intro a b w
              induction w with
              | nil => intro ha; exact ha
              | cons hadj_step tail ih =>
                intro ha
                have := h_all a.1 ha b.1 b.2 hadj_step
                exact ih this
            exact h_walk ⟨u2, hu2_ne_q⟩ ⟨p, hpq_ne⟩ p_walk hu2_in_D
          exact hD_sub hp_in_D hp_S
        have hw_sD : w ∈ sD := Set.mem_union_left S hw_D
        have hadj_pw : (G.induce sD).Adj ⟨p, hp_mem_D⟩ ⟨w, hw_sD⟩ := hpw_adj
        have hw_ne_q : (⟨w, hw_sD⟩ : sD) ≠ ⟨q, hq_mem_D⟩ := by
          intro h
          have : w = q := congrArg Subtype.val h
          exact hD_sub hw_D (this ▸ hq_S)
        have h_ge_2 : 2 ≤ (G.induce sD).degree ⟨p, hp_mem_D⟩ := by
          rw [← SimpleGraph.card_neighborSet_eq_degree]
          let bad : Finset ((G.induce sD).neighborSet ⟨p, hp_mem_D⟩) :=
            {⟨⟨w, hw_sD⟩, hadj_pw⟩, ⟨⟨q, hq_mem_D⟩, hadj_pq_s⟩}
          have h_card : bad.card = 2 := by
            apply Finset.card_pair
            intro h
            exact hw_ne_q (congrArg Subtype.val h)
          have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
          have h_le := Finset.card_le_card h_sub
          rwa [h_card, Finset.card_univ] at h_le
        have h_le_3 : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≤ 3 := by
          have h_le : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≤ G.degree p := by
            rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
            refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            obtain rfl : u = v := congrArg Subtype.val h; rfl
          rw [h_cubic p] at h_le; exact h_le
        have h_ne_3 : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≠ 3 := by
          intro h_deg3
          have hu1_in_C' : u1 ∈ C := hu1_in_C
          have hu1_not_sD : u1 ∉ sD := hu1_notin_sD
          have h_emb_card : Fintype.card ((G.induce sD).neighborSet ⟨p, hp_mem_D⟩) = Fintype.card (G.neighborSet p) := by
            rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree, h_deg3, h_cubic p]
          have h_surj : ∀ z : V, G.Adj p z → z ∈ sD := by
            intro z hz
            let emb : (G.induce sD).neighborSet ⟨p, hp_mem_D⟩ ↪ G.neighborSet p :=
              ⟨fun w => ⟨w.1.1, w.2⟩, by
                rintro ⟨⟨a, ha⟩, ha_adj⟩ ⟨⟨b, hb⟩, hb_adj⟩ heq
                exact Subtype.ext (Subtype.ext (congrArg Subtype.val heq))⟩
            have h_bij : Function.Bijective ⇑emb :=
              (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, h_emb_card⟩
            obtain ⟨⟨⟨v, hv_sD⟩, hv_adj⟩, heq⟩ := h_bij.surjective ⟨z, hz⟩
            have : v = z := congrArg Subtype.val heq
            subst this; exact hv_sD
          obtain ⟨w_C, hw_C, hpw_C⟩ := port_has_neighbor_in_C p q hp_S hq_S hpq_ne
          have hw_C_sD := h_surj w_C hpw_C
          rcases hw_C_sD with hw_C_D | hw_C_S
          · exact hw_C_D.2 hw_C
          · exact (hC_sub hw_C) hw_C_S
        omega

      have h_deg_q_eq : (G.induce sD).degree ⟨q, hq_mem_D⟩ = 2 := by
        have hadj_qp_s : (G.induce sD).Adj ⟨q, hq_mem_D⟩ ⟨p, hp_mem_D⟩ := hadj_pq.symm
        obtain ⟨w, hw_D, hqw_adj⟩ : ∃ w ∈ D, G.Adj q w := by
          by_contra h_none
          push Not at h_none
          have h_all : ∀ z ∈ D, ∀ v : V, v ≠ p → G.Adj z v → v ∈ D := by
            intro z hz v hv_ne_p hadj_zv
            by_contra hv_not_D
            have hv_S := h_sealed_D z hz v hadj_zv hv_not_D
            rw [hS_eq] at hv_S
            rcases hv_S with rfl | rfl
            · exact hv_ne_p rfl
            · exact h_none z hz hadj_zv.symm
          have hu2_ne_p : u2 ≠ p := fun h => hu2_Sc (by subst h; exact hp_S)
          have h_preconn := h_no_cut_vertex p
          have h_reach := h_preconn ⟨u2, hu2_ne_p⟩ ⟨q, hpq_ne.symm⟩
          obtain ⟨p_walk⟩ := h_reach
          have hq_in_D : q ∈ D := by
            have h_walk : ∀ (a b : ↥({p}ᶜ : Set V)), (G.induce ({p}ᶜ : Set V)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
              intro a b w
              induction w with
              | nil => intro ha; exact ha
              | cons hadj_step tail ih =>
                intro ha
                have := h_all a.1 ha b.1 b.2 hadj_step
                exact ih this
            exact h_walk ⟨u2, hu2_ne_p⟩ ⟨q, hpq_ne.symm⟩ p_walk hu2_in_D
          exact hD_sub hq_in_D hq_S
        have hw_sD : w ∈ sD := Set.mem_union_left S hw_D
        have hadj_qw : (G.induce sD).Adj ⟨q, hq_mem_D⟩ ⟨w, hw_sD⟩ := hqw_adj
        have hw_ne_p : (⟨w, hw_sD⟩ : sD) ≠ ⟨p, hp_mem_D⟩ := by
          intro h
          have : w = p := congrArg Subtype.val h
          exact hD_sub hw_D (this ▸ hp_S)
        have h_ge_2 : 2 ≤ (G.induce sD).degree ⟨q, hq_mem_D⟩ := by
          rw [← SimpleGraph.card_neighborSet_eq_degree]
          let bad : Finset ((G.induce sD).neighborSet ⟨q, hq_mem_D⟩) :=
            {⟨⟨w, hw_sD⟩, hadj_qw⟩, ⟨⟨p, hp_mem_D⟩, hadj_qp_s⟩}
          have h_card : bad.card = 2 := by
            apply Finset.card_pair
            intro h
            exact hw_ne_p (congrArg Subtype.val h)
          have h_sub : bad ⊆ Finset.univ := Finset.subset_univ bad
          have h_le := Finset.card_le_card h_sub
          rwa [h_card, Finset.card_univ] at h_le
        have h_le_3 : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≤ 3 := by
          have h_le : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≤ G.degree q := by
            rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
            refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
            rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
            obtain rfl : u = v := congrArg Subtype.val h; rfl
          rw [h_cubic q] at h_le; exact h_le
        have h_ne_3 : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≠ 3 := by
          intro h_deg3
          have h_emb_card : Fintype.card ((G.induce sD).neighborSet ⟨q, hq_mem_D⟩) = Fintype.card (G.neighborSet q) := by
            rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree, h_deg3, h_cubic q]
          have h_surj : ∀ z : V, G.Adj q z → z ∈ sD := by
            intro z hz
            let emb : (G.induce sD).neighborSet ⟨q, hq_mem_D⟩ ↪ G.neighborSet q :=
              ⟨fun w => ⟨w.1.1, w.2⟩, by
                rintro ⟨⟨a, ha⟩, ha_adj⟩ ⟨⟨b, hb⟩, hb_adj⟩ heq
                exact Subtype.ext (Subtype.ext (congrArg Subtype.val heq))⟩
            have h_bij : Function.Bijective ⇑emb :=
              (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, h_emb_card⟩
            obtain ⟨⟨⟨v, hv_sD⟩, hv_adj⟩, heq⟩ := h_bij.surjective ⟨z, hz⟩
            have : v = z := congrArg Subtype.val heq
            subst this; exact hv_sD
          obtain ⟨w_C, hw_C, hqw_C⟩ := port_has_neighbor_in_C q p hq_S hp_S hpq_ne.symm
          have hw_C_sD := h_surj w_C hqw_C
          rcases hw_C_sD with hw_C_D | hw_C_S
          · exact hw_C_D.2 hw_C
          · exact (hC_sub hw_C) hw_C_S
        omega

      let gadget : TwoAttachmentGadget G := {
        s := sD
        p := p
        q := q
        hp_mem := hp_mem_D
        hq_mem := hq_mem_D
        h_ne := hpq_ne
        h_proper := h_proper_D
        h_deg_p := by convert h_deg_p_eq
        h_deg_q := by convert h_deg_q_eq
        h_deg_rest := by
          intro v hv_ne_p hv_ne_q
          convert h_deg_rest_all_D v hv_ne_p hv_ne_q
        h_sealed := h_sealed_sD
        h_size := h_size_D
      }
      refine ⟨gadget, ?_⟩
      have hu2_sD : u2 ∈ sD := Set.mem_union_left S hu2_in_D
      have hu2_not_pq : u2 ∉ ({p, q} : Set V) := by
        rw [← hS_eq]; exact hu2_Sc
      exact ⟨u2, hu2_sD, hu2_not_pq⟩

    · -- p not adjacent to q on side D
      have h_deg_p_pos : 0 < (G.induce sD).degree ⟨p, hp_mem_D⟩ := by
        obtain ⟨w, hw_D, hpw_adj⟩ : ∃ w ∈ D, G.Adj p w := by
          by_contra h_none
          push Not at h_none
          have h_all : ∀ z ∈ D, ∀ v : V, v ≠ q → G.Adj z v → v ∈ D := by
            intro z hz v hv_ne_q hadj_zv
            by_contra hv_not_D
            have hv_S := h_sealed_D z hz v hadj_zv hv_not_D
            rw [hS_eq] at hv_S
            rcases hv_S with rfl | rfl
            · exact h_none z hz hadj_zv.symm
            · exact hv_ne_q rfl
          have hu2_ne_q : u2 ≠ q := fun h => hu2_Sc (by subst h; exact hq_S)
          have h_preconn := h_no_cut_vertex q
          have h_reach := h_preconn ⟨u2, hu2_ne_q⟩ ⟨p, hpq_ne⟩
          obtain ⟨p_walk⟩ := h_reach
          have hp_in_D : p ∈ D := by
            have h_walk : ∀ (a b : ↥({q}ᶜ : Set V)), (G.induce ({q}ᶜ : Set V)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
              intro a b w
              induction w with
              | nil => intro ha; exact ha
              | cons hadj_step tail ih =>
                intro ha
                have := h_all a.1 ha b.1 b.2 hadj_step
                exact ih this
            exact h_walk ⟨u2, hu2_ne_q⟩ ⟨p, hpq_ne⟩ p_walk hu2_in_D
          exact hD_sub hp_in_D hp_S
        have hw_sD : w ∈ sD := Set.mem_union_left S hw_D
        have hadj : (G.induce sD).Adj ⟨p, hp_mem_D⟩ ⟨w, hw_sD⟩ := hpw_adj
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_sD⟩, hadj⟩⟩

      have h_deg_q_pos : 0 < (G.induce sD).degree ⟨q, hq_mem_D⟩ := by
        obtain ⟨w, hw_D, hqw_adj⟩ : ∃ w ∈ D, G.Adj q w := by
          by_contra h_none
          push Not at h_none
          have h_all : ∀ z ∈ D, ∀ v : V, v ≠ p → G.Adj z v → v ∈ D := by
            intro z hz v hv_ne_p hadj_zv
            by_contra hv_not_D
            have hv_S := h_sealed_D z hz v hadj_zv hv_not_D
            rw [hS_eq] at hv_S
            rcases hv_S with rfl | rfl
            · exact hv_ne_p rfl
            · exact h_none z hz hadj_zv.symm
          have hu2_ne_p : u2 ≠ p := fun h => hu2_Sc (by subst h; exact hp_S)
          have h_preconn := h_no_cut_vertex p
          have h_reach := h_preconn ⟨u2, hu2_ne_p⟩ ⟨q, hpq_ne.symm⟩
          obtain ⟨p_walk⟩ := h_reach
          have hq_in_D : q ∈ D := by
            have h_walk : ∀ (a b : ↥({p}ᶜ : Set V)), (G.induce ({p}ᶜ : Set V)).Walk a b → a.1 ∈ D → b.1 ∈ D := by
              intro a b w
              induction w with
              | nil => intro ha; exact ha
              | cons hadj_step tail ih =>
                intro ha
                have := h_all a.1 ha b.1 b.2 hadj_step
                exact ih this
            exact h_walk ⟨u2, hu2_ne_p⟩ ⟨q, hpq_ne.symm⟩ p_walk hu2_in_D
          exact hD_sub hq_in_D hq_S
        have hw_sD : w ∈ sD := Set.mem_union_left S hw_D
        have hadj : (G.induce sD).Adj ⟨q, hq_mem_D⟩ ⟨w, hw_sD⟩ := hqw_adj
        rw [← SimpleGraph.card_neighborSet_eq_degree]
        exact Fintype.card_pos_iff.mpr ⟨⟨⟨w, hw_sD⟩, hadj⟩⟩

      have h_deg_p_le3 : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≤ 3 := by
        have h_le : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≤ G.degree p := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
          rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
          obtain rfl : u = v := congrArg Subtype.val h; rfl
        rw [h_cubic p] at h_le; exact h_le

      have h_deg_q_le3 : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≤ 3 := by
        have h_le : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≤ G.degree q := by
          rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
          refine Fintype.card_le_of_injective (fun w => ⟨w.1.1, w.2⟩) ?_
          rintro ⟨⟨u, hu⟩, hu_adj⟩ ⟨⟨v, hv⟩, hv_adj⟩ h
          obtain rfl : u = v := congrArg Subtype.val h; rfl
        rw [h_cubic q] at h_le; exact h_le

      have h_deg_p_ne3 : (G.induce sD).degree ⟨p, hp_mem_D⟩ ≠ 3 := by
        intro h_deg3
        obtain ⟨w_C, hw_C, hpw_C⟩ := port_has_neighbor_in_C p q hp_S hq_S hpq_ne
        have h_emb_card : Fintype.card ((G.induce sD).neighborSet ⟨p, hp_mem_D⟩) = Fintype.card (G.neighborSet p) := by
          rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree, h_deg3, h_cubic p]
        have h_surj : ∀ z : V, G.Adj p z → z ∈ sD := by
          intro z hz
          let emb : (G.induce sD).neighborSet ⟨p, hp_mem_D⟩ ↪ G.neighborSet p :=
            ⟨fun w => ⟨w.1.1, w.2⟩, by
              rintro ⟨⟨a, ha⟩, ha_adj⟩ ⟨⟨b, hb⟩, hb_adj⟩ heq
              exact Subtype.ext (Subtype.ext (congrArg Subtype.val heq))⟩
          have h_bij : Function.Bijective ⇑emb :=
            (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, h_emb_card⟩
          obtain ⟨⟨⟨v, hv_sD⟩, hv_adj⟩, heq⟩ := h_bij.surjective ⟨z, hz⟩
          have : v = z := congrArg Subtype.val heq
          subst this; exact hv_sD
        have hw_C_sD := h_surj w_C hpw_C
        rcases hw_C_sD with hw_C_D | hw_C_S
        · exact hw_C_D.2 hw_C
        · exact (hC_sub hw_C) hw_C_S

      have h_deg_q_ne3 : (G.induce sD).degree ⟨q, hq_mem_D⟩ ≠ 3 := by
        intro h_deg3
        obtain ⟨w_C, hw_C, hqw_C⟩ := port_has_neighbor_in_C q p hq_S hp_S hpq_ne.symm
        have h_emb_card : Fintype.card ((G.induce sD).neighborSet ⟨q, hq_mem_D⟩) = Fintype.card (G.neighborSet q) := by
          rw [SimpleGraph.card_neighborSet_eq_degree, SimpleGraph.card_neighborSet_eq_degree, h_deg3, h_cubic q]
        have h_surj : ∀ z : V, G.Adj q z → z ∈ sD := by
          intro z hz
          let emb : (G.induce sD).neighborSet ⟨q, hq_mem_D⟩ ↪ G.neighborSet q :=
            ⟨fun w => ⟨w.1.1, w.2⟩, by
              rintro ⟨⟨a, ha⟩, ha_adj⟩ ⟨⟨b, hb⟩, hb_adj⟩ heq
              exact Subtype.ext (Subtype.ext (congrArg Subtype.val heq))⟩
          have h_bij : Function.Bijective ⇑emb :=
            (Fintype.bijective_iff_injective_and_card ⇑emb).mpr ⟨emb.injective, h_emb_card⟩
          obtain ⟨⟨⟨v, hv_sD⟩, hv_adj⟩, heq⟩ := h_bij.surjective ⟨z, hz⟩
          have : v = z := congrArg Subtype.val heq
          subst this; exact hv_sD
        have hw_C_sD := h_surj w_C hqw_C
        rcases hw_C_sD with hw_C_D | hw_C_S
        · exact hw_C_D.2 hw_C
        · exact (hC_sub hw_C) hw_C_S

      by_cases h_both_two_D : (G.induce sD).degree ⟨p, hp_mem_D⟩ = 2 ∧ (G.induce sD).degree ⟨q, hq_mem_D⟩ = 2
      · obtain ⟨h_deg_p_eq, h_deg_q_eq⟩ := h_both_two_D
        let gadget : TwoAttachmentGadget G := {
          s := sD
          p := p
          q := q
          hp_mem := hp_mem_D
          hq_mem := hq_mem_D
          h_ne := hpq_ne
          h_proper := h_proper_D
          h_deg_p := by convert h_deg_p_eq
          h_deg_q := by convert h_deg_q_eq
          h_deg_rest := by
            intro v hv_ne_p hv_ne_q
            convert h_deg_rest_all_D v hv_ne_p hv_ne_q
          h_sealed := h_sealed_sD
          h_size := h_size_D
        }
        refine ⟨gadget, ?_⟩
        have hu2_sD : u2 ∈ sD := Set.mem_union_left S hu2_in_D
        have hu2_not_pq : u2 ∉ ({p, q} : Set V) := by
          rw [← hS_eq]; exact hu2_Sc
        exact ⟨u2, hu2_sD, hu2_not_pq⟩

      · push Not at h_both_two_D
        have hp_cases_D : (G.induce sD).degree ⟨p, hp_mem_D⟩ = 1 ∨ (G.induce sD).degree ⟨p, hp_mem_D⟩ = 2 := by omega
        have hq_cases_D : (G.induce sD).degree ⟨q, hq_mem_D⟩ = 1 ∨ (G.induce sD).degree ⟨q, hq_mem_D⟩ = 2 := by omega

        rcases hp_cases_D with hp1_D | hp2_D
        · rcases hq_cases_D with hq1_D | hq2_D
          · -- Deg p = 1, Deg q = 1 on D: flip to Dᶜ
            classical
            have : Fintype (Dᶜ : Set V) := Subtype.fintype _
            have (v : (Dᶜ : Set V)) : Fintype ((G.induce (Dᶜ : Set V)).neighborSet v) := Subtype.fintype _

            have hp_Dcomp : p ∈ (Dᶜ : Set V) := fun hp_D => (hD_sub hp_D) hp_S
            have hq_Dcomp : q ∈ (Dᶜ : Set V) := fun hq_D => (hD_sub hq_D) hq_S

            have h_proper_comp_D : (Dᶜ : Set V) ≠ Set.univ := by
              intro h_univ
              have hu2_univ : u2 ∈ (Set.univ : Set V) := Set.mem_univ u2
              rw [← h_univ] at hu2_univ
              exact hu2_univ hu2_in_D

            have h_sealed_Dcomp : ∀ v ∈ (Dᶜ : Set V), v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ (Dᶜ : Set V) := by
              intro v hv_comp hv_ne_p hv_ne_q w hw_adj hw_D
              have hv_S := h_sealed_D w hw_D v hw_adj.symm hv_comp
              have hv_pq : v = p ∨ v = q := by
                have h := hv_S
                rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
              rcases hv_pq with h_eq_p | h_eq_q
              · exact hv_ne_p h_eq_p
              · exact hv_ne_q h_eq_q

            have h_deg_rest_Dcomp : ∀ v : (Dᶜ : Set V), (v : V) ≠ p → (v : V) ≠ q → (G.induce (Dᶜ : Set V)).degree v = 3 := by
              intro ⟨v, hv_comp⟩ hv_ne_p hv_ne_q
              have h_all : ∀ z, G.Adj v z → z ∈ (Dᶜ : Set V) := h_sealed_Dcomp v hv_comp hv_ne_p hv_ne_q
              have h_eq : (G.induce (Dᶜ : Set V)).degree ⟨v, hv_comp⟩ = G.degree v := by
                rw [← SimpleGraph.card_neighborSet_eq_degree, ← SimpleGraph.card_neighborSet_eq_degree]
                apply Fintype.card_congr
                exact {
                  toFun := fun a => ⟨a.1.1, a.2⟩
                  invFun := fun a => ⟨⟨a.1, h_all a.1 a.2⟩, a.2⟩
                  left_inv := by intro _; ext; rfl
                  right_inv := by intro _; ext; rfl
                }
              rw [h_eq, h_cubic v]

            have e_in_D : ∀ (x : V) (hx_S : x ∈ S) (hx_mem : x ∈ sD),
                {a : G.neighborSet x // (a : V) ∈ D} ≃ (G.induce sD).neighborSet ⟨x, hx_mem⟩ := by
              intro x hx_S hx_mem
              refine {
                toFun := fun ⟨⟨a, ha_adj⟩, ha_D⟩ => ⟨⟨a, Set.mem_union_left S ha_D⟩, ha_adj⟩
                invFun := fun ⟨⟨a, ha_s_mem⟩, ha_adj⟩ => ⟨⟨a, ha_adj⟩, ?_⟩
                left_inv := by intro _; ext; rfl
                right_inv := by intro _; ext; rfl
              }
              have ha_or : a ∈ D ∨ a ∈ S := ha_s_mem
              rcases ha_or with ha_D | ha_S
              · exact ha_D
              · exfalso
                have h_adj : G.Adj x a := ha_adj
                have hx_pq : x = p ∨ x = q := by
                  have h := hx_S
                  rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
                have ha_pq : a = p ∨ a = q := by
                  have h := ha_S
                  rwa [hS_eq, Set.mem_insert_iff, Set.mem_singleton_iff] at h
                rcases hx_pq with hxp | hxq <;> rcases ha_pq with hap | haq
                · rw [hxp, hap] at h_adj; exact G.irrefl h_adj
                · rw [hxp, haq] at h_adj; exact hadj_pq h_adj
                · rw [hxq, hap] at h_adj; exact hadj_pq h_adj.symm
                · rw [hxq, haq] at h_adj; exact G.irrefl h_adj

            have e_out_D : ∀ (x : V) (hx_comp : x ∈ (Dᶜ : Set V)),
                {a : G.neighborSet x // (a : V) ∉ D} ≃ (G.induce (Dᶜ : Set V)).neighborSet ⟨x, hx_comp⟩ := by
              intro x hx_comp
              refine {
                toFun := fun ⟨⟨a, ha_adj⟩, ha_not_D⟩ => ⟨⟨a, ha_not_D⟩, ha_adj⟩
                invFun := fun ⟨⟨a, ha_comp⟩, ha_adj⟩ => ⟨⟨a, ha_adj⟩, ha_comp⟩
                left_inv := by intro _; ext; rfl
                right_inv := by intro _; ext; rfl
              }

            have h_deg_p_Dcomp : (G.induce (Dᶜ : Set V)).degree ⟨p, hp_Dcomp⟩ = 2 := by
              have e_split_p :
                  {a : G.neighborSet p // (a : V) ∈ D} ⊕
                  {a : G.neighborSet p // (a : V) ∉ D} ≃ G.neighborSet p :=
                Equiv.sumCompl (fun (a : G.neighborSet p) => (a : V) ∈ D)
              have h_sum := Fintype.card_congr e_split_p
              rw [Fintype.card_sum] at h_sum
              rw [Fintype.card_congr (e_in_D p hp_S hp_mem_D)] at h_sum
              rw [Fintype.card_congr (e_out_D p hp_Dcomp)] at h_sum
              simp_rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
              rw [hp1_D, h_cubic p] at h_sum
              omega

            have h_deg_q_Dcomp : (G.induce (Dᶜ : Set V)).degree ⟨q, hq_Dcomp⟩ = 2 := by
              have e_split_q :
                  {a : G.neighborSet q // (a : V) ∈ D} ⊕
                  {a : G.neighborSet q // (a : V) ∉ D} ≃ G.neighborSet q :=
                Equiv.sumCompl (fun (a : G.neighborSet q) => (a : V) ∈ D)
              have h_sum := Fintype.card_congr e_split_q
              rw [Fintype.card_sum] at h_sum
              rw [Fintype.card_congr (e_in_D q hq_S hq_mem_D)] at h_sum
              rw [Fintype.card_congr (e_out_D q hq_Dcomp)] at h_sum
              simp_rw [SimpleGraph.card_neighborSet_eq_degree] at h_sum
              rw [hq1_D, h_cubic q] at h_sum
              omega

            have h_size_Dcomp : 2 * Fintype.card (Dᶜ : Set V) ≤ Fintype.card V := by
              have h_eq_union : (Dᶜ : Set V) = C ∪ S := by
                ext x
                simp only [Set.mem_compl_iff, Set.mem_union, Set.mem_diff]
                constructor
                · intro hx_not_D
                  by_cases hx_S : x ∈ S
                  · exact Or.inr hx_S
                  · by_contra hx_not_C
                    exact hx_not_D ⟨hx_S, hx_not_C⟩
                · rintro (hx_C | hx_S)
                  · intro hD
                    exact hD.2 hx_C
                  · intro hD
                    exact hD.1 hx_S
              rw [h_eq_union]
              have h_disj_sum : Fintype.card (C ∪ S) + Fintype.card (D ∪ S) ≤ Fintype.card V := by
                have h_sub : (C ∪ S) ∪ (D ∪ S) = Set.univ := by
                  ext x
                  simp only [Set.mem_union, Set.mem_diff, Set.mem_compl_iff, Set.mem_univ, iff_true]
                  by_cases hxS : x ∈ S
                  · exact Or.inl (Or.inr hxS)
                  · by_cases hxC : x ∈ C
                    · exact Or.inl (Or.inl hxC)
                    · exact Or.inr (Or.inl ⟨hxS, hxC⟩)
                have h_le := Set.card_union_le (C ∪ S) (D ∪ S)
                rw [h_sub, Fintype.card_univ] at h_le
                omega
              omega

            let gadget_comp : TwoAttachmentGadget G := {
              s := Dᶜ
              p := p
              q := q
              hp_mem := hp_Dcomp
              hq_mem := hq_Dcomp
              h_ne := hpq_ne
              h_proper := h_proper_comp_D
              h_deg_p := by convert h_deg_p_Dcomp
              h_deg_q := by convert h_deg_q_Dcomp
              h_deg_rest := by
                intro v hv_ne_p hv_ne_q
                convert h_deg_rest_Dcomp v hv_ne_p hv_ne_q
              h_sealed := h_sealed_Dcomp
              h_size := h_size_Dcomp
            }
            refine ⟨gadget_comp, ?_⟩
            have hu1_not_pq : u1 ∉ ({p, q} : Set V) := by
              rw [← hS_eq]
              exact hu1_Sc
            exact ⟨u1, ⟨hu1_notin_D, hu1_not_pq⟩⟩

          · -- Deg p = 1, Deg q = 2 on D: cut-shift on p
            exact cut_shift_gadget G h_min S p q hp_S hq_S hpq_ne hS_eq hadj_pq
              D hD_sub h_sealed_D sD rfl hp_mem_D hq_mem_D hp1_D hq2_D

        · -- Deg p = 2, so Deg q must be 1 on D: cut-shift on q with reversed ports
          have hq1_D : (G.induce sD).degree ⟨q, hq_mem_D⟩ = 1 := by
            rcases hq_cases_D with hq1 | hq2
            · exact hq1
            · exact False.elim (h_both_two_D hp2_D hq2)
          have hS_rev : S = {q, p} := by rw [hS_eq]; exact Set.pair_comm p q
          exact cut_shift_gadget G h_min S q p hq_S hp_S hpq_ne.symm hS_rev
            (fun hadj => hadj_pq hadj.symm)
            D hD_sub h_sealed_D sD rfl hq_mem_D hp_mem_D hq1_D hp2_D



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

end DavidNohejl.Erdos.EP64
