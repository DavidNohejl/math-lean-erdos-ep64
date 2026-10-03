module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ChordResolution
public import DavidNohejl.Erdos.EP64.InducedDegree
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
/-- **Shared bridge-pendant lemma** (needed by both `minimal_ce_no_cut_vertex`'s
  and `minimal_ce_no_cut_edge`'s proofs).
    If `C` is a proper, nonempty vertex set that is sealed against everything
    except a single boundary vertex `v0` via a single edge `v0–w` (`w ∈ C`),
    every vertex of `C` other than `w` has full degree 3 while `w` itself
    has degree 2 within `G.induce C` — i.e. `C` is a "pendant" component
    hanging off `v0` by exactly one edge — and `2 * |C| < |V|`, then this
    cannot happen in a minimal counterexample. -/
public theorem pendant_component_impossible
    {V : Type u} [Fintype V]
    (G : SimpleGraph V)
    (h_min : IsCubicMinimalCounterExample G)
    (C : Set V) [Fintype C]
    (h_proper : C ≠ Set.univ) (v0 w : V) (hw_mem : w ∈ C) (hv0_notin : v0 ∉ C)
    (hadj : G.Adj w v0)
    (h_sealed : ∀ x ∈ C, ∀ z, G.Adj x z → z ∉ C → z = v0)
    (h_deg_w : (G.induce C).deg (⟨w, hw_mem⟩ : C) = 2)
    (h_deg_rest : ∀ x : C, (x : V) ≠ w → (G.induce C).deg x = 3)
    (h_card_le : 2 * Fintype.card C < Fintype.card V) :
    False := by
  classical
  let w_C : C := ⟨w, hw_mem⟩
  let H := G.induce C

  -- 1. Degree-sum parity: ∑ deg = 2 * |E(H)| forces |C| to be odd
  have h_split : ∑ v : C, H.deg v = H.deg w_C + ∑ v ∈ Finset.univ.erase w_C, H.deg v := by
    rw [← Finset.add_sum_erase _ _ (Finset.mem_univ w_C)]
  rw [h_deg_w] at h_split

  have h_rest_sum : ∑ v ∈ Finset.univ.erase w_C, H.deg v = 3 * (Fintype.card C - 1) := by
    have h_const : ∀ v ∈ Finset.univ.erase w_C, H.deg v = 3 := by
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

  have h_w_card2 : (H.neighborSet w_C).ncard = 2 := h_deg_w

  -- 2. Extract the two distinct neighbors a_C, b_C of w inside C
  obtain ⟨a_C, ha_adj, b_C, hb_adj, hab_ne⟩ :
      ∃ u ∈ H.neighborSet w_C, ∃ v ∈ H.neighborSet w_C, u ≠ v := by
    have h_ge : 2 ≤ (H.neighborSet w_C).ncard := by
      rw [h_w_card2]
    exact Set.one_lt_ncard_iff_nontrivial.mp h_ge

  let a : V := a_C.1
  let b : V := b_C.1
  have ha_C : a ∈ C := a_C.2
  have hb_C : b ∈ C := b_C.2
  have ha_H_adj : H.Adj w_C a_C := (H.mem_neighborSet w_C a_C).mp ha_adj
  have hb_H_adj : H.Adj w_C b_C := (H.mem_neighborSet w_C b_C).mp hb_adj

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
    · -- Vertex is w: its neighbors in G_double are a_C, b_C, and w in the other copy
      subst hx_w
      let other_i : Fin 2 := match i with
        | ⟨0, _⟩ => ⟨1, by decide⟩
        | ⟨1, _⟩ => ⟨0, by decide⟩

      have h_other_ne : other_i ≠ i := by
        fin_cases i <;> decide

      let n1 : D_verts := ⟨a_C, i⟩
      let n2 : D_verts := ⟨b_C, i⟩
      let n3 : D_verts := ⟨w_C, other_i⟩

      have hn1_adj : n1 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; left
        exact ⟨rfl, ha_adj⟩
      have hn2_adj : n2 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; left
        exact ⟨rfl, hb_adj⟩
      have hn3_adj : n3 ∈ G_double.neighborFinset ⟨w_C, i⟩ := by
        rw [G_double.mem_neighborFinset]; right
        exact ⟨h_other_ne.symm, rfl, rfl⟩

      have h12 : n1 ≠ n2 := by
        intro h
        have : a_C = b_C := congrArg (fun p : D_verts => p.1) h
        exact hab_ne this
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
      have h_deg3 : (H.neighborSet x).ncard = 3 := h_deg_rest x hx_ne_val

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
      have h_finset_card : (H.neighborFinset x).card = 3 := by
        have h_eq : (H.neighborFinset x : Set C).ncard = (H.neighborFinset x).card :=
          Set.ncard_coe_finset (H.neighborFinset x)
        have h_set : (H.neighborFinset x : Set C) = H.neighborSet x := by
          ext y
          simp
        rw [h_set] at h_eq
        exact h_eq.symm.trans h_deg3

      have h_univ : (Finset.univ : Finset ↥(H.neighborFinset x)).card = (H.neighborFinset x).card := by
        rw [Finset.card_univ, Fintype.card_coe]

      rw [h_univ, h_finset_card] at h_le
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
  have h_min_deg : MinDegreeThree G_double := by
    intro v
    change G_double.deg v ≥ 3
    rw [SimpleGraph.deg_eq_degree] -- or `deg_eq_degree G_double v`
    exact h_min_deg_double v

  have h_not_avoids : ¬ AvoidsDyadic (CycleLengths G_double) :=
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
