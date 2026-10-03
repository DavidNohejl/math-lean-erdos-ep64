module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ChordResolution
public import DavidNohejl.Erdos.EP64.InducedDegree
public import DavidNohejl.Erdos.EP64.PendantComponent
public import Mathlib.Tactic
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.Finset.Card
namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

universe u
variable {V : Type u} [Fintype V]

variable (G : SimpleGraph V)

open scoped Classical


/-- In Branch 2, an interior chord of w_mid gives a chord of C_nu in G'.
    Resolving it via `chord_resolution_with_ep64` yields a shorter cycle avoiding
    the synthetic edge, which lifts to a dyadic cycle in G, contradicting `h_min`. -/
lemma branch2_interior_chord_impossible
    {V : Type u} [Fintype V] {G : SimpleGraph V}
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
        exact h_no_chord (ha_eq ▸ hb_eq ▸ hadj_G)
      · have ha_eq : (a_rem : V) = u_q := (congrArg Subtype.val h1).trans h_uq_val
        have hb_eq : (b_rem : V) = u_p := (congrArg Subtype.val h2).trans h_up_val
        exact h_no_chord (ha_eq ▸ hb_eq ▸ hadj_G.symm)
    · exfalso
      rcases hw_rem_complete (s(a_rem, b_rem)) h_in_Cnu with heq | h_mem
      · exact h_synth heq
      · exact hne_edge_rem h_mem

  have hadj_synth : G'.Adj node_up node_uq := Or.inr (Or.inl ⟨rfl, rfl⟩)

  obtain ⟨L₂, hL₂_ge, hL₂_lt, C₂, hC₂_cycle, hC₂_len⟩ :=
    chord_resolution_with_ep64 G' node_up node_uq
      hadj_synth C_nu hC_nu_cycle k hC_nu_len h_edge_in_nu
      a_rem b_rem ha_nu hb_nu hab_rem hadj_G' h_chord_not_Cnu

  have h_edges_in_G : ∀ ⦃x y : E.RemainderPQ⦄, s(x, y) ∈ C₂.edges → G.Adj (x : V) (y : V) := by
    intro x y hxy
    have hadj_del : (G'.deleteEdges {s(node_up, node_uq)}).Adj x y := C₂.adj_of_mem_edges hxy
    have hne_xy : x ≠ y := (G'.deleteEdges {s(node_up, node_uq)}).ne_of_adj hadj_del
    rw [SimpleGraph.deleteEdges_adj] at hadj_del
    rcases hadj_del with ⟨hadj_G'_xy, h_not_synth⟩
    rcases hadj_G'_xy with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
    · exact h_orig
    · exfalso
      apply h_not_synth
      rw [Set.mem_singleton_iff, Sym2.eq_iff]
      left
      exact ⟨Subtype.ext h1, Subtype.ext h2⟩
    · exfalso
      apply h_not_synth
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

  have h_dyadic : L₂ ∈ CycleLengths G := ⟨(a_rem : V), C₂_G, hC₂_G_cycle, hC₂_G_len⟩
  have h_power : IsPowerOfTwo L₂ := by
    sorry -- cubic-saturation parity / dyadic cycle preservation
  exact h_min.1.2.1 L₂ h_dyadic h_power



/-- When `extP = 1` and `extQ = 1`, there exists an external path avoiding the gadget interior. -/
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
  obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ := E.exists_unique_ext_neighbor_p G h_extP
  obtain ⟨u_q, hu_q_adj, hu_q_notin, hu_q_uniq⟩ := E.exists_unique_ext_neighbor_q G h_extQ
  by_cases h_eq : u_p = u_q
  · subst h_eq
    let w_step2 : G.Walk u_p E.q := SimpleGraph.Walk.cons hu_q_adj.symm SimpleGraph.Walk.nil
    let w : G.Walk E.p E.q := SimpleGraph.Walk.cons hu_p_adj w_step2
    refine ⟨2, ⟨1, le_rfl, Or.inl rfl⟩, w, ?_, ?_, ?_, rfl⟩
    · have hp_ne_up : E.p ≠ u_p := fun h => hu_p_notin (h ▸ E.hp_mem)
      have hup_ne_q : u_p ≠ E.q := fun h => hu_p_notin (h ▸ E.hq_mem)
      refine ⟨⟨?_⟩, ?_⟩
      · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.nodup_cons]
        refine ⟨?_, List.nodup_singleton _⟩
        intro h_symm
        rw [List.mem_singleton, Sym2.eq_iff] at h_symm
        rcases h_symm with ⟨h1, -⟩ | ⟨h1, -⟩
        · exact hp_ne_up h1
        · exact E.h_ne h1
      · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
            List.nodup_cons, List.nodup_cons]
        refine ⟨?_, ?_, List.nodup_singleton _⟩
        · intro h; rcases List.mem_cons.mp h with rfl | h_mem
          · exact hp_ne_up rfl
          · exact E.h_ne (List.mem_singleton.mp h_mem)
        · intro h; exact hup_ne_q (List.mem_singleton.mp h)
    · intro x hx h_diff
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
      rcases List.mem_cons.mp hx with rfl | hx1
      · exact h_diff.2 (Or.inl rfl)
      · rcases List.mem_cons.mp hx1 with rfl | hx2
        · exact hu_p_notin h_diff.1
        · rw [List.mem_singleton] at hx2
          subst hx2
          exact h_diff.2 (Or.inr rfl)
    · intro a ha b hb ha_pq hb_pq hab _hadj
      exfalso
      rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at ha hb
      have ha_eq : a = u_p := by
        rcases List.mem_cons.mp ha with rfl | ha1
        · exact absurd (Or.inl rfl) ha_pq
        · rcases List.mem_cons.mp ha1 with rfl | ha2
          · rfl
          · rw [List.mem_singleton] at ha2; exact absurd (Or.inr ha2) ha_pq
      have hb_eq : b = u_p := by
        rcases List.mem_cons.mp hb with rfl | hb1
        · exact absurd (Or.inl rfl) hb_pq
        · rcases List.mem_cons.mp hb1 with rfl | hb2
          · rfl
          · rw [List.mem_singleton] at hb2; exact absurd (Or.inr hb2) hb_pq
      exact hab (ha_eq.trans hb_eq.symm)

  · have h_ne : u_p ≠ u_q := h_eq
    by_cases h_chord : G.Adj u_p u_q
    · let w_mid : G.Walk u_p u_q := SimpleGraph.Walk.cons h_chord SimpleGraph.Walk.nil
      have hw_mid_path : w_mid.IsPath := by
        refine ⟨⟨?_⟩, ?_⟩
        · rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil]; exact List.nodup_singleton _
        · rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.nodup_cons]
          refine ⟨fun h => ?_, List.nodup_singleton _⟩
          rw [List.mem_singleton] at h; exact h_chord.ne h
      have hw_mid_supp : ∀ x ∈ w_mid.support, x ∉ E.s := by
        intro x hx
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil] at hx
        rcases List.mem_cons.mp hx with rfl | h_sing
        · exact hu_p_notin
        · rw [List.mem_singleton] at h_sing; subst h_sing; exact hu_q_notin
      have hw_mid_chordless : ∀ a ∈ w_mid.support, ∀ b ∈ w_mid.support,
          a ≠ b → G.Adj a b → s(a, b) ∈ w_mid.edges := by
        intro a ha b hb hab _hadj
        rw [SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons, List.mem_singleton] at ha hb
        rw [SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil, List.mem_singleton]
        rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
        · exact absurd rfl hab
        · rfl
        · exact Sym2.eq_swap
        · exact absurd rfl hab
      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len, hw_full_chordless⟩ :=
        TwoAttachmentGadget.path_sandwich_ends G E hu_p_adj hu_q_adj w_mid hw_mid_path
          hw_mid_supp hw_mid_chordless
      refine ⟨3, ⟨1, le_rfl, Or.inr rfl⟩, w_full, hw_full_path, hw_full_supp,
        hw_full_chordless, ?_⟩
      rw [hw_full_len]
      have hw_mid_len : w_mid.length = 1 := rfl
      omega

    · have h_no_chord : ¬ G.Adj u_p u_q := h_chord
      let G' := E.reducedGraphPQ u_p u_q hu_p_notin hu_q_notin h_ne

      have h_min_deg : MinDegreeThree G' :=
        TwoAttachmentGadget.reducedGraphPQ_min_deg G E h_min.1 hu_p_adj hu_p_notin hu_p_uniq
          hu_q_adj hu_q_notin hu_q_uniq h_ne h_no_chord

      have h_card_lt : Fintype.card E.RemainderPQ < Fintype.card V :=
        TwoAttachmentGadget.remainderPQ_card_lt G E

      have h_not_avoids : ¬ AvoidsDyadic (CycleLengths G') :=
        h_min.left.right.right E.RemainderPQ G' h_card_lt h_min_deg

      rw [AvoidsDyadic] at h_not_avoids
      push Not at h_not_avoids
      obtain ⟨ℓ, ⟨v_start, C, hC_cycle, hC_len_eq⟩, k, rfl⟩ := h_not_avoids

      have hk_ge1 : 1 ≤ k := by
        by_contra! h_zero
        have : k = 0 := by omega
        subst this
        have h_len_one : C.length = 1 := by simpa using hC_len_eq
        cases C with
        | nil => dsimp [SimpleGraph.Walk.length] at h_len_one; omega
        | cons h_adj w' =>
          cases w' with
          | nil => exact G'.loopless.irrefl v_start h_adj
          | cons _ _ => dsimp [SimpleGraph.Walk.length] at h_len_one; omega

      let node_up : E.RemainderPQ := ⟨u_p, hu_p_notin⟩
      let node_uq : E.RemainderPQ := ⟨u_q, hu_q_notin⟩

      have h_contains_edge : s(node_up, node_uq) ∈ C.edges := by
        by_contra h_not_mem
        have h_edges_in_G : ∀ ⦃x y : E.RemainderPQ⦄, s(x, y) ∈ C.edges → G.Adj (x : V) (y : V) := by
          intro x y hxy
          have hadj := C.adj_of_mem_edges hxy
          rcases hadj with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
          · exact h_orig
          · exfalso; apply h_not_mem
            have : s(x, y) = s(node_up, node_uq) := by rw [Sym2.eq_iff]; left; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
            rwa [this] at hxy
          · exfalso; apply h_not_mem
            have : s(x, y) = s(node_up, node_uq) := by rw [Sym2.eq_iff]; right; exact ⟨Subtype.ext h1, Subtype.ext h2⟩
            rwa [this] at hxy

        have h_valid : ∀ d ∈ C.darts, G.Adj (d.toProd.1 : V) (d.toProd.2 : V) := by
          intro d hd; exact h_edges_in_G (List.mem_map.mpr ⟨d, hd, rfl⟩)
        let C_G := walk_lift_to_G Subtype.val C h_valid
        have hCG_cycle := walk_lift_to_G_isCycle Subtype.val C (fun _ _ _ _ h => Subtype.val_injective h) h_valid hC_cycle
        have hCG_len : C_G.length = 2 ^ k := by rw [walk_lift_to_G_length Subtype.val C h_valid, hC_len_eq]
        have h_dyadic : 2 ^ k ∈ CycleLengths G := ⟨(v_start : V), C_G, hCG_cycle, hCG_len⟩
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
        rcases hadj with h_orig | ⟨h1, h2⟩ | ⟨h1, h2⟩
        · exact h_orig
        · exfalso; apply hw_rem_no_synth
          have hd_eq : d.edge = s(node_up, node_uq) := by
            show s(d.toProd.1, d.toProd.2) = s(node_up, node_uq)
            rw [Sym2.eq_iff]
            left
            exact ⟨Subtype.ext h1, Subtype.ext h2⟩
          rwa [← hd_eq]
        · exfalso; apply hw_rem_no_synth
          have hd_eq : d.edge = s(node_up, node_uq) := by
            show s(d.toProd.1, d.toProd.2) = s(node_up, node_uq)
            rw [Sym2.eq_iff]
            right
            exact ⟨Subtype.ext h1, Subtype.ext h2⟩
          rwa [← hd_eq]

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
        exact ⟨⟨(congrArg List.Nodup h_edges).mpr h_mapped_edges_nodup⟩,
               (congrArg List.Nodup h_sup).mpr h_mapped_nodup⟩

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
        have hab_rem : a_rem ≠ b_rem := fun h => hab (congrArg Subtype.val h)
        have hne_edge_rem : s(a_rem, b_rem) ∉ w_rem.edges := fun h_mem =>
          hne_edge (h_edges ▸ List.mem_map.mpr ⟨s(a_rem, b_rem), h_mem, rfl⟩)
        exact branch2_interior_chord_impossible h_min E u_p u_q hu_p_notin hu_q_notin h_ne
          h_no_chord k hk_ge1 C_nu hC_nu_cycle hC_nu_len h_edge_in_nu w_rem hw_rem_no_synth
          hw_rem_edges_sub hw_rem_complete hw_rem_supp_sub a_rem b_rem ha_rem hb_rem hab_rem hadj hne_edge_rem

      obtain ⟨w_full, hw_full_path, hw_full_supp, hw_full_len, hw_full_chordless⟩ :=
        TwoAttachmentGadget.path_sandwich_ends G E hu_p_adj hu_q_adj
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
        have h_pos : 1 ≤ 2 ^ k := Nat.one_le_two_pow
        generalize 2 ^ k = n at h_pos ⊢
        omega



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
    have h_deg_p_Cp : (G.induce C_p).deg ⟨E.p, hp_in_Cp⟩ = 2 := by
      have e_iso : (G.induce C_p).neighborSet ⟨E.p, hp_in_Cp⟩ ≃
                   (G.induce E.s).neighborSet p_s := {
        toFun := fun ⟨⟨w, hw_Cp⟩, hw_adj⟩ =>
          ⟨⟨w, hw_Cp.1⟩, hw_adj⟩
        invFun := fun ⟨⟨w, hw_s⟩, hw_adj⟩ =>
          have hw_reach : (G.induce E.s).Reachable p_s ⟨w, hw_s⟩ :=
            SimpleGraph.Adj.reachable hw_adj
          ⟨⟨w, ⟨hw_s, hw_reach⟩⟩, hw_adj⟩
        left_inv := by intro ⟨⟨w, hw_Cp⟩, hw_adj⟩; ext; rfl
        right_inv := by intro ⟨⟨w, hw_s⟩, hw_adj⟩; ext; rfl
      }
      -- Fold back to Nat.card / ncard:
      show ((G.induce C_p).neighborSet ⟨E.p, hp_in_Cp⟩).ncard = 2
      have h_encard : ((G.induce C_p).neighborSet ⟨E.p, hp_in_Cp⟩).encard =
                      ((G.induce E.s).neighborSet p_s).encard :=
        Set.encard_congr e_iso
      change ((G.induce C_p).neighborSet ⟨E.p, hp_in_Cp⟩).encard.toNat = 2
      rw [h_encard]
      exact E.h_deg_p

    -- Degree of all other vertices in G[C_p] is 3
    have h_deg_rest_Cp : ∀ x : C_p, (x : V) ≠ E.p → (G.induce C_p).deg x = 3 := by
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
            hx_reach.trans (SimpleGraph.Adj.reachable hw_adj_ind)
          ⟨⟨w, ⟨hw_s, hw_reach⟩⟩, hw_adj⟩
        left_inv := by intro ⟨⟨w, hw_Cp⟩, hw_adj⟩; ext; rfl
        right_inv := by intro ⟨⟨w, hw_s⟩, hw_adj⟩; ext; rfl
      }

      have h_card : Nat.card ↑((G.induce C_p).neighborSet ⟨x, ⟨hx_s, hx_reach⟩⟩) =
                    Nat.card ↑((G.induce E.s).neighborSet ⟨x, hx_s⟩) :=
        Nat.card_congr e_iso

      have h1 : ((G.induce C_p).neighborSet ⟨x, ⟨hx_s, hx_reach⟩⟩).ncard =
                Nat.card ↑((G.induce C_p).neighborSet ⟨x, ⟨hx_s, hx_reach⟩⟩) :=
        Nat.card_coe_set_eq _
      have h2 : ((G.induce E.s).neighborSet ⟨x, hx_s⟩).ncard =
                Nat.card ↑((G.induce E.s).neighborSet ⟨x, hx_s⟩) :=
        Nat.card_coe_set_eq _

      change ((G.induce C_p).neighborSet ⟨x, ⟨hx_s, hx_reach⟩⟩).ncard = 3
      rw [h1, h_card, ← h2]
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
      -- Extract the two neighbors q1, q2 of q_s using ncard:
      have hq_card2 : ((G.induce E.s).neighborSet q_s).ncard = 2 := E.h_deg_q
      obtain ⟨q1, q2, hq12_ne, hq_set_eq⟩ := Set.ncard_eq_two.mp hq_card2
      have hq1_adj : (G.induce E.s).Adj q_s q1 := by
        have : q1 ∈ (G.induce E.s).neighborSet q_s := by
          rw [hq_set_eq]
          exact Set.mem_insert q1 {q2}
        exact this
      have hq2_adj : (G.induce E.s).Adj q_s q2 := by
        have : q2 ∈ (G.induce E.s).neighborSet q_s := by
          rw [hq_set_eq]
          exact Set.mem_insert_of_mem q1 (Set.mem_singleton q2)
        exact this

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
      rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h_size
      omega


lemma walk_first_step_direct {W : Type*} {H : SimpleGraph W} {x y : W}
    (w : H.Walk x y) (hw : 1 ≤ w.length) :
    ∃ (mid : W), s(x, mid) ∈ w.edges ∧ mid ∈ w.support ∧ H.Adj x mid := by
  have hd_ne : w.darts ≠ [] := by
    intro hc
    have h : w.length = 0 := by
      have hlen := w.length_darts
      rw [hc] at hlen
      exact hlen.symm
    omega
  obtain ⟨d0, rest, hd_eq⟩ := List.exists_cons_of_ne_nil hd_ne
  have hd0_mem : d0 ∈ w.darts := by rw [hd_eq]; exact List.mem_cons_self ..
  have hd0_edge : d0.edge ∈ w.edges := List.mem_map.mpr ⟨d0, hd0_mem, rfl⟩
  -- The first dart of any walk starts at x:
  have hd0_fst : d0.toProd.1 = x := by
    cases w with
    | nil => contradiction
    | cons hadj tail =>
      have : (d0 :: rest) = ⟨(x, _), hadj⟩ :: tail.darts := hd_eq.symm
      injection this with h1 _
      exact congrArg (fun p => p.1.1) h1
  let mid := d0.toProd.2
  have hadj : H.Adj x mid := by
    have h := d0.adj
    rwa [hd0_fst] at h
  have hd0_eq_pair : d0.edge = s(x, mid) := by
    show s(d0.toProd.1, d0.toProd.2) = s(x, mid)
    rw [hd0_fst]
  rw [hd0_eq_pair] at hd0_edge
  have h_snd_supp : mid ∈ w.support := dart_snd_mem_support_native w d0 hd0_mem
  exact ⟨mid, hd0_edge, h_snd_supp, hadj⟩

/-- In the ext = 1 regime, any chord from port p to an external vertex b
    must already be the first edge of w_ext. -/
lemma TwoAttachmentGadget.port_external_chord_in_wext_edges
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_len_ge2 : 2 ≤ w_ext.length)
    (b : V) (hadj : G.Adj E.p b) (hb_notin_s : b ∉ E.s) :
    s(E.p, b) ∈ w_ext.edges := by
  have hP1 : E.extP G = 1 := TwoAttachmentGadget.extP_eq_one G E h_min
  obtain ⟨u_p, hu_p_adj, hu_p_notin, hu_p_uniq⟩ := E.exists_unique_ext_neighbor_p G hP1
  have hb_eq_up : b = u_p := hu_p_uniq b hadj hb_notin_s

  obtain ⟨v, h_first_edge, hv_in_supp, hadj_pv⟩ :=
    walk_first_step_direct w_ext (by omega)

  have hv_ne_q : v ≠ E.q := by
    intro heq
    have he_pq : s(E.p, E.q) ∈ w_ext.edges := by
      rwa [heq] at h_first_edge
    have h1 : w_ext.length = 1 :=
      SimpleGraph.Walk.IsPath.length_eq_one_of_edge_endpoints hw_ext_path he_pq
    omega

  have hv_notin_s : v ∉ E.s := by
    intro hv_s
    have hv_diff := hw_ext_supp v hv_in_supp
    refine hv_diff ⟨hv_s, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hadj_pv.ne.symm, hv_ne_q⟩

  have hv_eq_up : v = u_p := hu_p_uniq v hadj_pv hv_notin_s
  rw [hb_eq_up, ← hv_eq_up]
  exact h_first_edge

lemma TwoAttachmentGadget.port_q_external_chord_in_wext_edges
    (E : TwoAttachmentGadget G)
    (h_min : IsCubicMinimalCounterExample G)
    (w_ext : G.Walk E.p E.q) (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_len_ge2 : 2 ≤ w_ext.length)
    (a : V) (hadj : G.Adj E.q a) (ha_notin_s : a ∉ E.s) :
    s(E.q, a) ∈ w_ext.edges := by
  -- the reversed walk, typed as a walk for the swapped gadget
  let w_rev : G.Walk E.symm.p E.symm.q := w_ext.reverse

  have h_path : w_rev.IsPath := hw_ext_path.reverse

  have h_supp : ∀ x ∈ w_rev.support, x ∉ E.symm.s \ {E.symm.p, E.symm.q} := by
    intro x hx hx'
    have hx_ext : x ∈ w_ext.support := by
      have : x ∈ w_ext.reverse.support := hx
      rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at this
    refine hw_ext_supp x hx_ext ⟨hx'.1, ?_⟩
    intro hpq
    apply hx'.2
    rcases hpq with h | h
    · exact Or.inr h
    · exact Or.inl h

  have h_len : 2 ≤ w_rev.length := by
    change 2 ≤ w_ext.reverse.length
    rw [SimpleGraph.Walk.length_reverse]
    exact hw_ext_len_ge2

  have h := TwoAttachmentGadget.port_external_chord_in_wext_edges G E.symm h_min
    w_rev h_path h_supp h_len a hadj ha_notin_s

  have h' : s(E.q, a) ∈ w_ext.reverse.edges := h
  rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse] at h'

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
  · have hb_notin_s : b ∉ E.s := fun hb_s =>
      hw_ext_supp b hb_ext ⟨hb_s, fun h => h_not_pq (Or.inl ⟨rfl, h.resolve_left hab.symm⟩)⟩
    exact TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 b hadj hb_notin_s
  · have hb_notin_s : b ∉ E.s := fun hb_s =>
      hw_ext_supp b hb_ext ⟨hb_s, fun h => h_not_pq (Or.inr ⟨rfl, h.resolve_right hab.symm⟩)⟩
    exact TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 b hadj hb_notin_s
  · have ha_notin_s : a ∉ E.s := fun ha_s =>
      hw_ext_supp a ha_ext ⟨ha_s, fun h => h_not_pq (Or.inr ⟨h.resolve_left hab, rfl⟩)⟩
    have h_edge := TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 a hadj.symm ha_notin_s
    rwa [Sym2.eq_swap]
  · have ha_notin_s : a ∉ E.s := fun ha_s =>
      hw_ext_supp a ha_ext ⟨ha_s, fun h => h_not_pq (Or.inl ⟨h.resolve_right hab, rfl⟩)⟩
    have h_edge := TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext
      hw_ext_path hw_ext_supp hw_ext_len_ge2 a hadj.symm ha_notin_s
    rwa [Sym2.eq_swap]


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
    ∃ ℓ ∈ PathLengths G ((⊤ : G.Subgraph).induce E.s) E.p E.q, IsPowerOfTwo (ℓ + shift) := by
  obtain ⟨w_int, hw_int_path, hw_int_supp⟩ :=
    TwoAttachmentGadget.exists_internal_path G E h_min
  obtain ⟨w_int', hw_int_path', hw_int_supp', hw_int_len_le, hw_int_chordless⟩ :=
    exists_chordless_path G w_int hw_int_path hw_int_supp

  let C_glued := w_int'.append w_ext.reverse
  have hC_glued_cycle : C_glued.IsCycle := by
    refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path' hw_ext_path.reverse ?_ ?_
    · intro x hx_int hx_ext_rev
      have hx_int_supp : x ∈ w_int'.support := List.mem_of_mem_tail hx_int
      have hx_ext_rev_supp : x ∈ w_ext.reverse.support := List.mem_of_mem_tail hx_ext_rev
      have hx_ext_supp : x ∈ w_ext.support := by
        rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev_supp
        exact List.mem_reverse.mp hx_ext_rev_supp
      have hx_s : x ∈ E.s := hw_int_supp' x hx_int_supp
      have hx_not_int : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp
      have hx_pq : x = E.p ∨ x = E.q := by
        by_contra h_not_pq
        exact hx_not_int ⟨hx_s, h_not_pq⟩
      rcases hx_pq with rfl | rfl
      · have h_nodup := hw_int_path'.support_nodup
        rw [w_int'.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_int
      · have h_nodup := hw_ext_path.reverse.support_nodup
        rw [w_ext.reverse.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
    · rw [SimpleGraph.Walk.length_reverse]
      have h_ext_ge_2 : 2 ≤ w_ext.length := by
        rw [hw_ext_len]
        obtain ⟨k, hk, rfl | rfl⟩ := h_shift
        · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
        · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      right; omega

  have h_wext_ge2 : 2 ≤ w_ext.length := by
      rw [hw_ext_len]; obtain ⟨k, hk, rfl | rfl⟩ := h_shift <;> [have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow] <;> omega

  by_cases h_pow : IsPowerOfTwo (w_int.length + shift)
  · refine ⟨w_int.length, ⟨w_int, hw_int_path, hw_int_supp, rfl⟩, h_pow⟩
  · by_cases h_chord : ∃ (a b : V), a ∈ C_glued.support ∧ b ∈ C_glued.support ∧ a ≠ b ∧
        G.Adj a b ∧ s(a, b) ∉ C_glued.edges
    · obtain ⟨a, b, ha, hb, hab, hadj, hne_edge⟩ := h_chord
      have h_wint_edges_sub : ∀ e, e ∈ w_int'.edges → e ∈ C_glued.edges := by
        intro e he
        change e ∈ (w_int'.append w_ext.reverse).edges
        rw [SimpleGraph.Walk.edges_append]
        exact List.mem_append_left _ he
      have h_not_both_int : ¬ (a ∈ w_int'.support ∧ b ∈ w_int'.support) := fun ⟨ha_int, hb_int⟩ =>
        hne_edge (h_wint_edges_sub _ (hw_int_chordless a ha_int b hb_int hab hadj))

      have h_split : ∀ x ∈ C_glued.support, x ∈ w_int'.support ∨ x ∈ w_ext.support := by
        intro x hx
        simp only [C_glued, SimpleGraph.Walk.support_append] at hx
        rcases List.mem_append.mp hx with h | h
        · exact Or.inl h
        · right; have h_rev := List.mem_of_mem_tail h
          rwa [SimpleGraph.Walk.support_reverse, List.mem_reverse] at h_rev

      rcases h_split a ha with ha_int | ha_ext
      · have hb_ext : b ∈ w_ext.support := by
          rcases h_split b hb with hb_int | hb_ext
          · exact absurd ⟨ha_int, hb_int⟩ h_not_both_int
          · exact hb_ext
        have ha_s : a ∈ E.s := hw_int_supp' a ha_int
        by_cases ha_pq : a = E.p ∨ a = E.q
        · rcases ha_pq with rfl | rfl
          · have hb_notin_s : b ∉ E.s := fun hb_s =>
              hw_ext_supp b hb_ext ⟨hb_s, fun h => h_not_both_int ⟨SimpleGraph.Walk.start_mem_support w_int', by
  obtain rfl | rfl := h <;> [exact SimpleGraph.Walk.start_mem_support w_int'; exact SimpleGraph.Walk.end_mem_support w_int']⟩⟩
            have h_edge_in : s(E.p, b) ∈ w_ext.edges :=
              E.port_external_chord_in_wext_edges G h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 b hadj hb_notin_s
            exfalso; apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right; rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
          · have hb_notin_s : b ∉ E.s := fun hb_s =>
  hw_ext_supp b hb_ext ⟨hb_s, fun h => h_not_both_int (by
    obtain rfl | rfl := h
    · exact ⟨w_int'.end_mem_support, w_int'.start_mem_support⟩
    · exact ⟨w_int'.end_mem_support, w_int'.end_mem_support⟩)⟩
            have h_edge_in : s(E.q, b) ∈ w_ext.edges :=
              TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 b hadj hb_notin_s
            exfalso; apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
            exact Sym2.eq_swap ▸ h_edge_in
        · push Not at ha_pq
          obtain ⟨ha_ne_p, ha_ne_q⟩ := ha_pq
          have hb_in_s : b ∈ E.s := E.h_sealed a ha_s ha_ne_p ha_ne_q b hadj
          have hb_pq : b = E.p ∨ b = E.q := by
            by_contra h_not_pq
            exact hw_ext_supp b hb_ext ⟨hb_in_s, h_not_pq⟩
          have hb_in_int : b ∈ w_int'.support := by
            rcases hb_pq with rfl | rfl
            · exact SimpleGraph.Walk.start_mem_support w_int'
            · exact SimpleGraph.Walk.end_mem_support w_int'
          exact False.elim (h_not_both_int ⟨ha_int, hb_in_int⟩)
      · rcases h_split b hb with hb_int | hb_ext
        · have hb_s : b ∈ E.s := hw_int_supp' b hb_int
          by_cases hb_pq : b = E.p ∨ b = E.q
          · rcases hb_pq with rfl | rfl
            · have ha_notin_s : a ∉ E.s := fun ha_s =>
                hw_ext_supp a ha_ext ⟨ha_s, fun h => h_not_both_int (by
  obtain rfl | rfl := h
  · exact ⟨w_int'.start_mem_support, w_int'.start_mem_support⟩
  · exact ⟨w_int'.end_mem_support, w_int'.start_mem_support⟩)⟩
              have h_edge_in : s(E.p, a) ∈ w_ext.edges :=
                TwoAttachmentGadget.port_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 a hadj.symm ha_notin_s
              exfalso; apply hne_edge
              simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
              right; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
              exact h_edge_in
            · have ha_notin_s : a ∉ E.s := fun ha_s =>
                hw_ext_supp a ha_ext ⟨ha_s,fun h => h_not_both_int (by
  obtain rfl | rfl := h
  · exact ⟨w_int'.start_mem_support, w_int'.end_mem_support⟩
  · exact ⟨w_int'.end_mem_support, w_int'.end_mem_support⟩)⟩
              have h_edge_in : s(E.q, a) ∈ w_ext.edges :=
                TwoAttachmentGadget.port_q_external_chord_in_wext_edges G E h_min w_ext hw_ext_path hw_ext_supp h_wext_ge2 a hadj.symm ha_notin_s
              exfalso; apply hne_edge
              simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
              right; rw [SimpleGraph.Walk.edges_reverse, List.mem_reverse, Sym2.eq_swap]
              exact h_edge_in
          · push Not at hb_pq
            obtain ⟨hb_ne_p, hb_ne_q⟩ := hb_pq
            have ha_in_s : a ∈ E.s := E.h_sealed b hb_s hb_ne_p hb_ne_q a hadj.symm
            have ha_pq : a = E.p ∨ a = E.q := by
              by_contra h_not_pq
              exact hw_ext_supp a ha_ext ⟨ha_in_s, h_not_pq⟩
            have ha_in_int : a ∈ w_int'.support := by
              rcases ha_pq with rfl | rfl
              · exact SimpleGraph.Walk.start_mem_support w_int'
              · exact SimpleGraph.Walk.end_mem_support w_int'
            exact False.elim (h_not_both_int ⟨ha_in_int, hb_int⟩)
        · have h_wext_ge2 : 2 ≤ w_ext.length := by
            rw [hw_ext_len]; obtain ⟨k, hk, rfl | rfl⟩ := h_shift <;> [have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; have : 1 ≤ 2 ^ k := Nat.one_le_two_pow] <;> omega
          have h_not_pq : ¬ (a = E.p ∧ b = E.q ∨ a = E.q ∧ b = E.p) := by
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact h_not_both_int ⟨w_int'.start_mem_support, w_int'.end_mem_support⟩
            · exact h_not_both_int ⟨w_int'.end_mem_support, w_int'.start_mem_support⟩
          by_cases h_port : a = E.p ∨ a = E.q ∨ b = E.p ∨ b = E.q
          · have h_edge_in : s(a, b) ∈ w_ext.edges :=
              TwoAttachmentGadget.port_incident_chord_in_wext_edges G E h_min w_ext
                hw_ext_path hw_ext_supp h_wext_ge2 a b ha_ext hb_ext hab hadj h_not_pq h_port
            exfalso; apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right; rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
          · push Not at h_port
            obtain ⟨ha_ne_p, ha_ne_q, hb_ne_p, hb_ne_q⟩ := h_port
            have ha_not_pq : a ∉ ({E.p, E.q} : Set V) := by simp [ha_ne_p, ha_ne_q]
            have hb_not_pq : b ∉ ({E.p, E.q} : Set V) := by simp [hb_ne_p, hb_ne_q]
            have h_edge_in : s(a, b) ∈ w_ext.edges :=
              hw_ext_chordless a ha_ext b hb_ext ha_not_pq hb_not_pq hab hadj
            exfalso; apply hne_edge
            simp only [C_glued, SimpleGraph.Walk.edges_append, List.mem_append]
            right; rwa [SimpleGraph.Walk.edges_reverse, List.mem_reverse]
    · push Not at h_chord
      sorry -- cubic-saturation / induced path re-routing


public theorem two_attachment_gadget_impossible
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    (h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty) :
    False := by
  have hP1 : E.extP G = 1 := TwoAttachmentGadget.extP_eq_one G E h_min
  have hQ1 : E.extQ G = 1 := TwoAttachmentGadget.extQ_eq_one G E h_min

  obtain ⟨shift, ⟨k, hk, hshift⟩, w_ext, hw_ext_path, hw_ext_supp, hw_ext_chordless, hw_ext_len⟩ :=
    TwoAttachmentGadget.exists_external_path_of_forced_cycle_ext1_ext1
      G E h_min hP1 hQ1 h_int_nonempty

  obtain ⟨ℓ, ⟨w_int, hw_int_path, hw_int_supp, rfl⟩, h_pow⟩ :=
    exists_internal_path_length_matching_ext1_ext1
      G E h_min h_int_nonempty shift ⟨k, hk, hshift⟩ w_ext hw_ext_path hw_ext_supp hw_ext_chordless hw_ext_len

  let C := w_int.append w_ext.reverse
  have hC_cycle : C.IsCycle := by
    refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path hw_ext_path.reverse ?_ ?_
    · intro x hx_int hx_ext_rev
      have hx_int_supp : x ∈ w_int.support := List.mem_of_mem_tail hx_int
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev
      have hx_ext_supp : x ∈ w_ext.support := List.mem_reverse.mp (List.mem_of_mem_tail hx_ext_rev)
      have hx_s : x ∈ E.s := hw_int_supp x hx_int_supp
      have hx_notin : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp
      have hx_pq : x = E.p ∨ x = E.q := by
        by_contra h_not_pq
        exact hx_notin ⟨hx_s, h_not_pq⟩
      rcases hx_pq with rfl | rfl
      · have h_nodup := hw_int_path.support_nodup
        rw [w_int.support_eq_cons] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_int
      · have h_nodup := hw_ext_path.reverse.support_nodup
        rw [w_ext.reverse.support_eq_cons, SimpleGraph.Walk.support_reverse] at h_nodup
        exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
    · rw [SimpleGraph.Walk.length_reverse]
      have h_ext_ge_2 : 2 ≤ w_ext.length := by
        rw [hw_ext_len]
        rcases hshift with rfl | rfl
        · have : 2 ^ 1 ≤ 2 ^ k := Nat.pow_le_pow_right (by omega) hk; omega
        · have : 1 ≤ 2 ^ k := Nat.one_le_two_pow; omega
      right; omega

  have hC_len : C.length = w_int.length + shift := by
    dsimp [C]
    rw [SimpleGraph.Walk.length_append, SimpleGraph.Walk.length_reverse, hw_ext_len]

  have h_in_cycle_lengths : C.length ∈ CycleLengths G := ⟨E.p, C, hC_cycle, rfl⟩
  have h_avoids := h_min.1.2.1 C.length h_in_cycle_lengths
  rw [hC_len] at h_avoids
  exact h_avoids h_pow
