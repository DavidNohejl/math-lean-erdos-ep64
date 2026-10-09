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

/--A smart constructor for TwoAttachmentGadget -/
@[expose]
public def TwoAttachmentGadget.ofSealed
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h_cubic : ∀ v, G.deg v = 3)
    (s : Set V) (p q : V) (hp : p ∈ s) (hq : q ∈ s) (hne : p ≠ q)
    (h_proper : s ≠ Set.univ)
    (h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ s)
    (h_deg_p : (G.induce s).deg ⟨p, hp⟩ = 2)
    (h_deg_q : (G.induce s).deg ⟨q, hq⟩ = 2)
    (h_size : 2 * Nat.card ↥s ≤ Nat.card V + 2) :
    TwoAttachmentGadget G where
  s := s
  p := p
  q := q
  hp_mem := hp
  hq_mem := hq
  h_ne := hne
  h_proper := h_proper
  h_deg_p := h_deg_p
  h_deg_q := h_deg_q
  h_deg_rest := fun ⟨v, hv⟩ hvp hvq =>
    (induced_deg_of_sealed s v hv (h_sealed v hv hvp hvq)).trans (h_cubic v)
  h_sealed := h_sealed
  h_size := h_size

section OfSealed
variable {V : Type*} [Fintype V] {G : SimpleGraph V}
  (h_cubic : ∀ v, G.deg v = 3) (s : Set V) (p q : V) (hp : p ∈ s) (hq : q ∈ s)
  (hne : p ≠ q) (h_proper : s ≠ Set.univ)
  (h_sealed : ∀ v ∈ s, v ≠ p → v ≠ q → ∀ w, G.Adj v w → w ∈ s)
  (h_deg_p : (G.induce s).deg ⟨p, hp⟩ = 2) (h_deg_q : (G.induce s).deg ⟨q, hq⟩ = 2)
  (h_size : 2 * Nat.card ↥s ≤ Nat.card V + 2)

@[simp] public lemma TwoAttachmentGadget.ofSealed_s :
    (TwoAttachmentGadget.ofSealed h_cubic s p q hp hq hne h_proper
      h_sealed h_deg_p h_deg_q h_size).s = s := rfl
-- ofSealed_p, ofSealed_q likewise
end OfSealed


/-- Given a cut-vertex candidate `v₀` and a vertex `u ≠ v₀` whose component in `G - v₀`
    does not reach some vertex `z`, extracts the component `C` and an attachment `w` to `v₀`. -/
lemma exists_cut_vertex_attachment
    {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (v₀ u : V) (hu : u ≠ v₀) (z : V) (hz : z ≠ v₀)
    (h_not_reach : ¬(G.induce ({v₀}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨z, hz⟩) :
    ∃ (C : Set V) (w : V) (hw : w ∈ C),
      u ∈ C ∧
      v₀ ∉ C ∧
      (∀ k ∈ C, ∃ (hk_ne : k ≠ v₀), (G.induce ({v₀}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨k, hk_ne⟩) ∧
      (∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ v₀ → b ∈ C) ∧
      G.Adj w v₀ ∧
      (G.induce C).deg ⟨w, hw⟩ ≤ 2 := by
  classical
  let C : Set V := {k | ∃ hk : k ≠ v₀, (G.induce ({v₀}ᶜ : Set V)).Reachable ⟨u, hu⟩ ⟨k, hk⟩}
  have hu_in : u ∈ C := ⟨hu, SimpleGraph.Reachable.refl _⟩
  have hz_not : z ∉ C := fun ⟨_, hr⟩ => h_not_reach hr
  have h_proper : C ≠ Set.univ := fun h => hz_not (h ▸ Set.mem_univ z)
  have h_sealed : ∀ a ∈ C, ∀ b : V, G.Adj a b → b ≠ v₀ → b ∈ C := by
    intro a ⟨ha_ne, ha_r⟩ b hadj hb_ne
    exact ⟨hb_ne, ha_r.trans (SimpleGraph.Adj.reachable hadj)⟩
  have hv0_not : v₀ ∉ C := fun ⟨hne, _⟩ => hne rfl

  obtain ⟨⟨w, hw_C⟩, hw_deg_le_2⟩ := minimal_ce_proper_induced_low_degree G h_min C h_proper
  have hw_v_adj : G.Adj w v₀ := by
    by_contra h_not_adj
    have h_all_in : ∀ k : V, G.Adj w k → k ∈ C := fun k hadj =>
      h_sealed w hw_C k hadj (fun hk => h_not_adj (hk ▸ hadj))
    have h_deg_eq := induced_deg_of_sealed C w hw_C h_all_in
    have := h_min.deg_eq w
    omega

  refine ⟨C, w, hw_C, hu_in, hv0_not, fun k hk => hk, h_sealed, hw_v_adj, hw_deg_le_2⟩

/-- Exception for the balanced bridge.  `C` is sealed except for exactly two edges to `v0`,
and `C ∪ {v0}` hangs off `v0` by a single further edge.  Minimality alone cannot exclude the
case `2·(|C|+1) = |V|` (doubling the cap gives another counterexample of the same size).
This is the one assumption replacing `two_attachment_gadget_impossible` here. -/
@[expose] public def NoBalancedBridge {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (v0 : V) (C : Set V), v0 ∉ C →
    (∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C) →
    Nat.card {a : G.neighborSet v0 // (a : V) ∈ C} = 2 →
    2 * Nat.card ↥C < Nat.card V →
    2 * (Nat.card ↥C + 1) < Nat.card V

lemma pendant_via_exit {V : Type*} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G) (c : V) (C : Set V)
    (hc_notin : c ∉ C)
    (h_sealed : ∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ c → z ∈ C)
    (w : V) (hw_C : w ∈ C) (hw_adj : G.Adj w c)
    (hn_deg : Nat.card {a : G.neighborSet c // (a : V) ∈ C} = 1)
    (h_size : 2 * Nat.card ↥C < Nat.card V) : False := by
  classical
  have : Fintype ↥C := Fintype.ofFinite ↥C
  rw [Nat.card_eq_fintype_card] at hn_deg
  rw [Nat.card_eq_fintype_card, Nat.card_eq_fintype_card] at h_size
  -- body of build_pendant, with v0 replaced by c:
  have h_unique : ∀ a : V, G.Adj c a → a ∈ C → a = w := by
    intro a ha_adj ha_C
    obtain ⟨⟨⟨e0, he0_adj⟩, he0_C⟩, he0_uniq⟩ := Fintype.card_eq_one_iff.mp hn_deg
    have h1 := he0_uniq ⟨⟨a, ha_adj⟩, ha_C⟩
    have h2 := he0_uniq ⟨⟨w, hw_adj.symm⟩, hw_C⟩
    exact (congrArg (Subtype.val ∘ Subtype.val) h1).trans
      (congrArg (Subtype.val ∘ Subtype.val) h2).symm
  have h_deg_rest : ∀ z : C, (z : V) ≠ w → (G.induce C).deg z = 3 := by
    intro ⟨z, hz_C⟩ hz_ne
    have hz_not : ¬ G.Adj z c := fun h => hz_ne (h_unique z h.symm hz_C)
    have h_all_in : ∀ a : V, G.Adj z a → a ∈ C := fun a ha =>
      h_sealed z hz_C a ha (fun heq => by subst heq; exact hz_not ha)
    rw [induced_deg_of_sealed C z hz_C h_all_in]; exact h_min.deg_eq z
  have h_deg_w2 : (G.induce C).deg (⟨w, hw_C⟩ : C) = 2 :=
    induced_deg_of_one_exit h_min.deg_eq C hw_C hw_adj hc_notin
      (fun a ha hna => by
        by_contra hne
        exact hna (h_sealed w hw_C a ha hne))
  exact pendant_component_impossible G h_min C c w hw_C h_deg_w2 h_deg_rest h_size


/-- A minimal counterexample to Erdős–Gyárfás has no cut vertices. -/
public theorem minimal_ce_no_cut_vertex {V : Type u} [Fintype V]
    (G : SimpleGraph V) (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G) :
    ∀ (v : V), (G.induce {v}ᶜ).Preconnected := by
  classical
  intro v0
  by_contra h_preconn
  dsimp [SimpleGraph.Preconnected] at h_preconn
  push Not at h_preconn
  obtain ⟨⟨x, hx_ne⟩, ⟨y, hy_ne⟩, h_not_reach⟩ := h_preconn

  -- Unpack component and boundary for x
  -- 1. Extract component C_v and attachment w for vertex x (using target y)
  obtain ⟨C_v, w, hw_Cv, hx_in_Cv, hv0_notin_Cv, h_reach_Cv, h_sealed_Cv, hw_v_adj, hw_deg_le_2⟩ :=
    exists_cut_vertex_attachment h_min v0 x hx_ne y hy_ne h_not_reach

  -- 2. Extract component D_v and attachment w' for vertex y (using target x)
  obtain ⟨D_v, w', hw'_Dv, hy_in_Dv, hv0_notin_Dv, h_reach_Dv, h_sealed_Dv, hw'_v_adj, hw'_deg_le_2⟩ :=
    exists_cut_vertex_attachment h_min v0 y hy_ne x hx_ne (fun hr => h_not_reach hr.symm)

  -- 3. Disjointness of C_v and D_v via path concatenation
  have h_disj : ∀ z, z ∈ C_v → z ∈ D_v → False := by
    rintro z hzC hzD
    obtain ⟨hz_ne1, hrC⟩ := h_reach_Cv z hzC
    obtain ⟨hz_ne2, hrD⟩ := h_reach_Dv z hzD
    exact h_not_reach (hrC.trans hrD.symm)

  -- 4. Cross-non-membership facts preserved for downstream code
  have hy_not_Cv : y ∉ C_v := fun hy => h_disj y hy hy_in_Dv
  have hx_not_Dv : x ∉ D_v := fun hx => h_disj x hx_in_Cv hx
  have h_proper_Cv : C_v ≠ Set.univ := fun h => hy_not_Cv (h ▸ Set.mem_univ y)
  have h_proper_Dv : D_v ≠ Set.univ := fun h => hx_not_Dv (h ▸ Set.mem_univ x)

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
      have h_sum : 2 * (Fintype.card C_v + Fintype.card D_v) < 2 * Fintype.card V :=
        Nat.mul_lt_mul_of_pos_left h_disj_cards (by decide)
      rw [Nat.mul_add] at h_sum
      omega

  have build_pendant :
      ∀ (C : Set V),
        C ≠ Set.univ → v0 ∉ C →
        (∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C) →
        ∀ (w : V) (hw_C : w ∈ C), G.Adj w v0 →
        Nat.card {a : G.neighborSet v0 // (a : V) ∈ C} = 1 →
        2 * Nat.card ↥C < Nat.card V →
        False := by
    intro C _h_proper hv0_notin h_sealed w hw_C hw_adj hn_deg h_size
    exact pendant_via_exit h_min v0 C hv0_notin h_sealed w hw_C hw_adj hn_deg h_size

  have hn_deg3 : Fintype.card ↑(G.neighborSet v0) = 3 := h_min.card_neighborSet_eq v0

  have hn_sum : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} +
                Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} ≤ 3 := by
    linarith [e_sum, hn_deg3]

  have hn_C_ge1 : 1 ≤ Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C_v} := hn_C_pos
  have hn_D_ge1 : 1 ≤ Fintype.card {a : G.neighborSet v0 // (a : V) ∈ D_v} := hn_D_pos

  have build_gadget_two :
    ∀ (C : Set V), v0 ∉ C →
      (∀ w ∈ C, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ C) →
      Fintype.card {a : G.neighborSet v0 // (a : V) ∈ C} = 2 →
      2 * Nat.card ↥C < Nat.card V → False := by
    intro C hv0_notin h_sealed hn2 h_size
    -- the unique neighbour of v0 outside C
    have hout : Fintype.card {a : G.neighborSet v0 // ¬ ((a : V) ∈ C)} = 1 := by
      have := Fintype.card_subtype_compl (fun a : G.neighborSet v0 => (a : V) ∈ C)
      omega   -- uses hn2 and hn_deg3
    obtain ⟨⟨⟨z, hz_adj⟩, hz_notC⟩, hz_uniq⟩ := Fintype.card_eq_one_iff.mp hout
    have hz_only : ∀ b : V, G.Adj v0 b → b ∉ C → b = z := fun b hb hbC =>
      congrArg (Subtype.val ∘ Subtype.val) (hz_uniq ⟨⟨b, hb⟩, hbC⟩)
    have hzv0 : z ≠ v0 := hz_adj.ne.symm
    have hz_notX : z ∉ insert v0 C := by
      rintro (h | h)
      · exact hzv0 h
      · exact hz_notC h
    have hX_sealed : ∀ a ∈ insert v0 C, ∀ b : V, G.Adj a b → b ≠ z → b ∈ insert v0 C := by
      rintro a (rfl | ha) b hab hbz
      · by_cases hb : b ∈ C
        · exact Set.mem_insert_of_mem _ hb
        · exact absurd (hz_only b hab hb) hbz
      · by_cases hb : b = v0
        · exact Or.inl hb
        · exact Or.inr (h_sealed a ha b hab hb)
    have hX_deg : Nat.card {a : G.neighborSet z // (a : V) ∈ insert v0 C} = 1 := by
      have hv : ∀ x : {a : G.neighborSet z // (a : V) ∈ insert v0 C}, (x.1 : V) = v0 := by
        rintro ⟨⟨a, ha⟩, haX⟩
        rcases haX with h | haC
        · exact h
        · exact absurd (h_sealed a haC z ha.symm hzv0) hz_notC
      refine Nat.card_eq_one_iff_unique.mpr ⟨⟨fun a b => ?_⟩,
        ⟨⟨⟨v0, hz_adj.symm⟩, Set.mem_insert _ _⟩⟩⟩
      exact Subtype.ext (Subtype.ext ((hv a).trans (hv b).symm))
    have hn2N : Nat.card {a : G.neighborSet v0 // (a : V) ∈ C} = 2 := by
      rw [← Fintype.card_eq_nat_card]; exact hn2
    have hX_card : Nat.card ↥(insert v0 C) = Nat.card ↥C + 1 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq,
        Set.ncard_insert_of_notMem hv0_notin (Set.toFinite C)]
    exact pendant_via_exit h_min z (insert v0 C) hz_notX hX_sealed v0
      (Set.mem_insert _ _) hz_adj hX_deg
      (by rw [hX_card]; exact hBal v0 C hv0_notin h_sealed hn2N h_size)

  have small_component_impossible :
    ∀ (K : Set V), K ≠ Set.univ → v0 ∉ K →
      (∀ w ∈ K, ∀ z : V, G.Adj w z → z ≠ v0 → z ∈ K) →
      ∀ (w : V) (hw_K : w ∈ K), G.Adj w v0 →
      Nat.card {a : G.neighborSet v0 // (a : V) ∈ K} ≤ 2 →
      2 * Nat.card K < Nat.card V → False := by
    intro K h_proper hv0_notin h_sealed w hw_K hw_adj hn_le h_small
    classical
    have hn_pos : 0 < Nat.card {a : G.neighborSet v0 // (a : V) ∈ K} := by
      rw [Nat.card_pos_iff]
      exact ⟨⟨⟨⟨w, hw_adj.symm⟩, hw_K⟩⟩, inferInstance⟩
    by_cases hn1 : Nat.card {a : G.neighborSet v0 // (a : V) ∈ K} = 1
    · exact build_pendant K h_proper hv0_notin h_sealed w hw_K hw_adj hn1 h_small
    · have hn2 : Nat.card {a : G.neighborSet v0 // (a : V) ∈ K} = 2 := by omega
      have hn2' : Fintype.card {a : G.neighborSet v0 // (a : V) ∈ K} = 2 := by
        rw [Fintype.card_eq_nat_card]; exact hn2
      exact build_gadget_two K hv0_notin h_sealed hn2' (by omega)
  simp only [Fintype.card_eq_nat_card] at hn_sum hn_C_ge1 hn_D_ge1 h_smaller_exists
  rcases h_smaller_exists with h_small_C | h_small_D
  · exact small_component_impossible C_v h_proper_Cv hv0_notin_Cv h_sealed_Cv
      w hw_Cv hw_v_adj (by omega) h_small_C
  · exact small_component_impossible D_v h_proper_Dv hv0_notin_Dv h_sealed_Dv
      w' hw'_Dv hw'_v_adj (by omega) h_small_D
