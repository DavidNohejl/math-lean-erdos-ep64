module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ChordResolution
public import DavidNohejl.Erdos.EP64.InducedDegree
public import DavidNohejl.Erdos.EP64.PendantComponent
public import DavidNohejl.Erdos.EP64.ExistSeed
public import DavidNohejl.Erdos.EP64.CutVertex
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



/-! ### The one hypothesis: run lemma on the T side -/

/-- THE OPEN STATEMENT.  For a gadget `E` of minimal size, with seed exponent `j`
(`PathLenIn G E.s E.p E.q (2^j - 1)`), and external neighbours `u_p u_q` of `p q`,
there is a `u_p`–`u_q` path inside `Eˢᶜ` of length `μ` with `μ + 2^j + 1` a power of two.

Hypotheses are deliberately explicit.  NOT yet validated in the hard regime
(both sides dyadic-free); only random-graph sanity checks exist.  Expected to need:
dyadic-freeness of both sides (`h_noS`, `h_noT`) and the size condition `h_size_T`. -/
public def TSideRun : Prop :=
  ∀ {V : Type u} [Fintype V] (G : SimpleGraph V),
  DegreeThree G →
  ∀ (E : TwoAttachmentGadget G) {u_p u_q : V} (j : ℕ),
    G.Adj E.p u_p → G.Adj E.q u_q → u_p ∉ E.s → u_q ∉ E.s →
    u_p ≠ u_q → ¬ G.Adj u_p u_q → ¬ G.Adj E.p E.q →
    PathLenIn G E.s E.p E.q (2 ^ j - 1) →
    2 ≤ j →
    3 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V) →                 -- h_size_T (unbalanced case)
    AvoidsDyadic (CycleLengths G) →                       -- G dyadic-free
    ∃ μ, PathLenIn G (E.sᶜ) u_p u_q μ ∧ IsPowerOfTwo (μ + 2 ^ j + 1)


omit [Fintype V] in
/-- Gluing an internal gadget path `w_int` to an external path `w_ext.reverse` forms a cycle,
provided `w_int` is strictly internal to `E.s`, `w_ext` avoids `E.s \ {p, q}`, and `w_ext`
has length at least 2. -/
public lemma TwoAttachmentGadget.isCycle_append_reverse
    {G : SimpleGraph V}(E : TwoAttachmentGadget G)
    {w_int : G.Walk E.p E.q} (hw_int_path : w_int.IsPath)
    (hw_int_supp : ∀ x ∈ w_int.support, x ∈ E.s)
    {w_ext : G.Walk E.p E.q} (hw_ext_path : w_ext.IsPath)
    (hw_ext_supp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q})
    (hw_ext_ge_2 : 2 ≤ w_ext.length) :
    (w_int.append w_ext.reverse).IsCycle := by
  refine SimpleGraph.Walk.IsPath.isCycle_append hw_int_path hw_ext_path.reverse ?_ ?_
  · intro x hx_int hx_ext_rev
    have hx_int_supp' : x ∈ w_int.support := List.mem_of_mem_tail hx_int
    have hx_ext_rev_supp : x ∈ w_ext.reverse.support := List.mem_of_mem_tail hx_ext_rev
    have hx_ext_supp' : x ∈ w_ext.support := by
      rw [SimpleGraph.Walk.support_reverse] at hx_ext_rev_supp
      exact List.mem_reverse.mp hx_ext_rev_supp
    have hx_s : x ∈ E.s := hw_int_supp x hx_int_supp'
    have hx_notin : x ∉ E.s \ {E.p, E.q} := hw_ext_supp x hx_ext_supp'
    have hx_pq : x = E.p ∨ x = E.q := by
      by_contra h_not_pq
      exact hx_notin ⟨hx_s, h_not_pq⟩
    rcases hx_pq with rfl | rfl
    · have h_nodup := hw_int_path.support_nodup
      rw [← w_int.cons_tail_support] at h_nodup
      exact (List.nodup_cons.mp h_nodup).1 hx_int
    · have h_nodup := hw_ext_path.reverse.support_nodup
      rw [← w_ext.reverse.cons_tail_support] at h_nodup
      exact (List.nodup_cons.mp h_nodup).1 hx_ext_rev
  · rw [SimpleGraph.Walk.length_reverse]
    right
    omega

/-! ### 3. Gluing (reuses `isCycle_append_reverse`-style argument) -/
omit [Fintype V] in
/-- (ROUTINE) A `p`–`q` path in `S`, the two cut edges, and a `u_p`–`u_q` path in `Sᶜ`
glue to a cycle of length `ℓ + μ + 2`. -/
lemma TwoAttachmentGadget.exists_crossing_cycle
    {G : SimpleGraph V} (E : TwoAttachmentGadget G) {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q)
    {w_in : G.Walk E.p E.q} {w_out : G.Walk u_p u_q}
    (h_in : w_in.IsPath) (h_in_supp : ∀ x ∈ w_in.support, x ∈ E.s)
    (h_out : w_out.IsPath) (h_out_supp : ∀ x ∈ w_out.support, x ∉ E.s) :
    ∃ C : G.Walk E.p E.p, C.IsCycle ∧ C.length = w_in.length + w_out.length + 2 := by
  let w_ext : G.Walk E.p E.q := (SimpleGraph.Walk.cons hp w_out).concat hq.symm
  have hlen : w_ext.length = w_out.length + 2 := by simp [w_ext]
  -- support = p :: (w_out.support ++ [q]); p, q ∉ w_out.support (they lie in E.s), p ≠ q
  have hp_notin : E.p ∉ w_out.support := fun h => h_out_supp _ h E.hp_mem
  have hq_notin : E.q ∉ w_out.support := fun h => h_out_supp _ h E.hq_mem
  have hsupp_eq : w_ext.support = E.p :: (w_out.support ++ [E.q]) := by
    simp [w_ext, SimpleGraph.Walk.support_concat]
  have hpath : w_ext.IsPath := by
    rw [SimpleGraph.Walk.isPath_def, hsupp_eq]
    refine List.nodup_cons.mpr ⟨?_, ?_⟩
    · simp [hp_notin, E.h_ne]
    · exact (List.perm_append_singleton E.q w_out.support).nodup_iff.mpr
        (List.nodup_cons.mpr ⟨hq_notin, h_out.support_nodup⟩)

  have hsupp : ∀ x ∈ w_ext.support, x ∉ E.s \ {E.p, E.q} := by
    intro x hx hx'
    rw [hsupp_eq] at hx
    simp only [List.mem_cons, List.mem_append, List.not_mem_nil, or_false] at hx
    obtain ⟨hxs, hxpq⟩ := hx'
    rcases hx with rfl | hx | rfl
    · exact hxpq (by simp)
    · exact h_out_supp x hx hxs
    · exact hxpq (by simp)
  exact ⟨_, E.isCycle_append_reverse h_in h_in_supp hpath hsupp (by omega),
    by simp [hlen]; omega⟩


/-! ### 4. Main theorem, conditional on TSideRun -/
omit [Fintype V] in
/-- Among all gadgets of `G`, there is one with `Nat.card E.s` minimal. -/
public lemma exists_minimal_gadget {G : SimpleGraph V} (E : TwoAttachmentGadget G) :
    ∃ E' : TwoAttachmentGadget G,
      ∀ E'' : TwoAttachmentGadget G, Nat.card E'.s ≤ Nat.card E''.s := by
  classical
  have hex : ∃ n, ∃ E' : TwoAttachmentGadget G, Nat.card E'.s = n := ⟨_, E, rfl⟩
  obtain ⟨E', hn⟩ := Nat.find_spec hex
  exact ⟨E', fun E'' => hn ▸ Nat.find_min' hex ⟨E'', rfl⟩⟩

theorem exists_min_index (P : ℕ → Prop) (h : ∃ j, 2 ≤ j ∧ P j) :
    ∃ j, 2 ≤ j ∧ P j ∧ ∀ i, 2 ≤ i → i < j → ¬ P i := by
  classical
  have h' : ∃ j, 2 ≤ j ∧ P j := h
  refine ⟨Nat.find h', (Nat.find_spec h').1, (Nat.find_spec h').2, fun i hi hlt hP => ?_⟩
  exact Nat.find_min h' hlt ⟨hi, hP⟩

public theorem two_attachment_gadget_impossible_of_run
    (hRun : TSideRun.{u})
    {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (h_ne : u_p ≠ u_q) (h_nadj : ¬ G.Adj u_p u_q) (h_pq : ¬ G.Adj E.p E.q)
    (h_balanced_excluded : ∀ (E' : TwoAttachmentGadget G) (j : ℕ), 2 ≤ j →
      PathLenIn G E'.s E'.p E'.q (2 ^ j - 1) →
      (∀ i, 2 ≤ i → i < j → ¬ PathLenIn G E'.s E'.p E'.q (2 ^ i - 1)) →
      3 * 2 ^ j ≤ Nat.card (E'.sᶜ : Set V)) :
    False := by
  have h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty :=
    nonempty_interior_of_deg_two E.s E.hp_mem E.h_deg_p
  obtain ⟨j0, hj0, hseed0⟩ := TwoAttachmentGadget.exists_seed_S h_min E h_pq
  obtain ⟨j, hj, hseed, hminj⟩ := exists_min_index
    (fun j => PathLenIn G E.s E.p E.q (2 ^ j - 1)) ⟨j0, hj0, hseed0⟩
  obtain ⟨μ, hT, hpow⟩ :=
    hRun G h_min.2 E j hp hq hup huq h_ne h_nadj h_pq hseed hj
      (h_balanced_excluded E j hj hseed hminj) h_min.1.2.1
  obtain ⟨w_in, hw_in_path, hw_in_supp, hw_in_len⟩ := hseed
  obtain ⟨w_out, hw_out_path, hw_out_supp, hw_out_len⟩ := hT
  obtain ⟨C, hC_cycle, hC_len⟩ :=
    E.exists_crossing_cycle hp hq hw_in_path hw_in_supp hw_out_path hw_out_supp
  have h_len_eq : C.length = μ + 2 ^ j + 1 := by
    rw [hC_len, hw_in_len, hw_out_len]
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega

  have h_in_cycles : C.length ∈ CycleLengths G :=
    ⟨E.p, C, hC_cycle, rfl⟩

  rw [h_len_eq] at h_in_cycles
  exact h_min.1.2.1 _ h_in_cycles hpow

/-
  OPEN ITEMS (all explicit):
  * `TSideRun` : the single mathematical gap (run lemma, T side, incl. ring/series case).
  * `h_balanced_excluded` : balanced case |T| < 3·2^j not covered; needs a separate argument
    (e.g. use the T-side seed, or the old orientation).  Kept as a hypothesis.
  * ROUTINE sorries: exists_seed_S, exists_crossing_cycle, exists_minimal_gadget.
  * Cubicity is `h_min.2 : DegreeThree G` (i.e. `∀ v, G.deg v = 3`, also `h_min.deg_eq`);
    dyadic-freeness is `h_min.1.2.1 : AvoidsDyadic (CycleLengths G)`.
  * The assumptions `h_ne`, `h_nadj`, `h_pq` (u_p ≠ u_q, no chord u_p u_q, p not adjacent q)
    are the old shift-2 / shift-3 / chord cases; they still need their own short arguments.
-/

/-- Third neighbour of a cubic vertex. -/
lemma exists_third_nbr {G : SimpleGraph V} (h_min : IsCubicMinimalCounterExample G)
    {v x y : V} (_hx : G.Adj v x) (_hy : G.Adj v y) (_hxy : x ≠ y) :
    ∃ z, G.Adj v z ∧ z ≠ x ∧ z ≠ y := by
  classical
  by_contra h_none
  have h_sub : G.neighborFinset v ⊆ ({x, y} : Finset V) := by
    intro z hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton]
    by_contra hcon
    exact h_none ⟨z, hz, fun h => hcon (Or.inl h), fun h => hcon (Or.inr h)⟩
  have h_card := Finset.card_le_card h_sub
  have h3 : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.deg_eq_degree]
    exact h_min.deg_eq v
  have h2 : ({x, y} : Finset V).card ≤ 2 := Finset.card_le_two
  omega

/-- A cubic vertex with three distinct known neighbours has no others. -/
lemma nbr_of_three {G : SimpleGraph V} (h_min : IsCubicMinimalCounterExample G)
    {v x y z : V} (hx : G.Adj v x) (hy : G.Adj v y) (hz : G.Adj v z)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    ∀ n, G.Adj v n → n = x ∨ n = y ∨ n = z := by
  classical
  intro n hn
  by_contra! h
  obtain ⟨hnx, hny, hnz⟩ := h
  have hsub : ({x, y, z, n} : Finset V) ⊆ G.neighborFinset v := by
    intro t ht
    simp only [Finset.mem_insert, Finset.mem_singleton] at ht
    rw [SimpleGraph.mem_neighborFinset]
    rcases ht with rfl | rfl | rfl | rfl <;> assumption

  have h4 : ({x, y, z, n} : Finset V).card = 4 := by
    repeat rw [Finset.card_insert_of_notMem]
    · rfl
    all_goals aesop

  have h3 : (G.neighborFinset v).card = 3 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.deg_eq_degree]
    exact h_min.deg_eq v

  have h_le := Finset.card_le_card hsub
  rw [h4, h3] at h_le
  omega

/-- A set closed under adjacency contains everything reachable from it. -/
lemma reachable_closed {W : Type*} {K : SimpleGraph W} (R : Set W)
    (hR : ∀ a ∈ R, ∀ b, K.Adj a b → b ∈ R) {a b : W}
    (h : K.Reachable a b) (ha : a ∈ R) : b ∈ R := by
  obtain ⟨wk⟩ := h
  revert ha
  induction wk with
  | nil => intro ha; exact ha
  | cons hadj _ ih => intro ha; exact ih (hR _ ha _ hadj)

lemma TwoAttachmentGadget.no_shared_exit
    {G : SimpleGraph V} (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G) (E : TwoAttachmentGadget G) {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (hp_uniq : ∀ a, G.Adj E.p a → a ∉ E.s → a = u_p)
    (hq_uniq : ∀ a, G.Adj E.q a → a ∉ E.s → a = u_q)
    (h_eq : u_p = u_q) : False := by
  subst h_eq
  obtain ⟨z, hwz, hzp, hzq⟩ := exists_third_nbr h_min hp.symm hq.symm E.h_ne
  have hz_notS : z ∉ E.s := fun hz => hup (E.h_sealed z hz hzp hzq u_p hwz.symm)
  have h_pre := minimal_ce_no_cut_vertex G h_min hBal u_p
  refine hz_notS (mem_of_preconnected_compl_singleton G u_p h_pre E.s ?_
    E.hp_mem hp.ne hwz.ne.symm)
  intro a ha b hbw hab
  by_contra hb
  by_cases hap : a = E.p
  · exact hbw (hp_uniq b (hap ▸ hab) hb)
  · by_cases haq : a = E.q
    · exact hbw (hq_uniq b (haq ▸ hab) hb)
    · exact hb (E.h_sealed a ha hap haq b hab)

lemma TwoAttachmentGadget.no_adjacent_ports
    {G : SimpleGraph V} (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G)
    (E : TwoAttachmentGadget G)
    (hmin : ∀ E'' : TwoAttachmentGadget G, Nat.card E.s ≤ Nat.card E''.s)
    {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (hp_uniq : ∀ a, G.Adj E.p a → a ∉ E.s → a = u_p)
    (hq_uniq : ∀ a, G.Adj E.q a → a ∉ E.s → a = u_q)
    (hadj : G.Adj E.p E.q) : False := by
  have hqS := E.hq_mem
  have hpS := E.hp_mem
  have hqup : E.q ≠ u_p := fun h => hup (h ▸ hqS)
  have hpuq : E.p ≠ u_q := fun h => huq (h ▸ hpS)

  obtain ⟨a, hpa, haq, hau⟩ := exists_third_nbr h_min hadj hp hqup
  obtain ⟨b, hqb, hbp, hbu⟩ := exists_third_nbr h_min hadj.symm hq hpuq
  have ha_S : a ∈ E.s := by by_contra h; exact hau (hp_uniq a hpa h)
  have hb_S : b ∈ E.s := by by_contra h; exact hbu (hq_uniq b hqb h)
  have hap : a ≠ E.p := hpa.ne.symm
  have hbq : b ≠ E.q := hqb.ne.symm
  have NP := nbr_of_three h_min hadj hpa hp (Ne.symm haq) (Ne.symm hqup.symm) (Ne.symm hau.symm)
  have NQ := nbr_of_three h_min hadj.symm hqb hq (Ne.symm hbp) (Ne.symm hpuq.symm) (Ne.symm hbu.symm)

  by_cases hab : a = b
  · subst hab
    by_cases h_empty : E.s \ {E.p, E.q, a} = ∅
    · have h_deg3 := E.h_deg_rest ⟨a, ha_S⟩ hap haq
      have h_sub : (G.induce E.s).neighborFinset ⟨a, ha_S⟩ ⊆ {⟨E.p, hpS⟩, ⟨E.q, hqS⟩} := by
        intro ⟨w, hwS⟩ hw
        rw [SimpleGraph.mem_neighborFinset] at hw
        by_contra hcon
        have hw_diff : w ∈ E.s \ {E.p, E.q, a} := by
          refine ⟨hwS, ?_⟩
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hcon
          simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
          refine ⟨fun h => hcon.1 (Subtype.ext h), fun h => hcon.2 (Subtype.ext h), fun h => ?_⟩
          subst h
          exact G.loopless.irrefl _ hw
        rw [h_empty] at hw_diff
        exact hw_diff
      have h_card_le : ((G.induce E.s).neighborFinset ⟨a, ha_S⟩).card ≤ 2 :=
        (Finset.card_le_card h_sub).trans Finset.card_le_two
      have h_card3 : ((G.induce E.s).neighborFinset ⟨a, ha_S⟩).card = 3 := by
        rw [SimpleGraph.card_neighborFinset_eq_degree, ← SimpleGraph.deg_eq_degree, h_deg3]
      omega

    · obtain ⟨v, hv_diff⟩ := Set.nonempty_iff_ne_empty.mpr h_empty
      set K : Set V := E.s \ {E.p, E.q, a}
      have hvK : v ∈ K := hv_diff
      simp only [K, Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff, not_or] at hv_diff
      obtain ⟨-, hv_p, hv_q, hv_a⟩ := hv_diff
      have h_pre := minimal_ce_no_cut_vertex G h_min hBal a
      have hup_not_K : u_p ∉ K := fun h => hup h.1
      refine hup_not_K (mem_of_preconnected_compl_singleton G a h_pre K ?_ hvK hv_a hau.symm)
      intro z hz w hw_a hzw
      have hzS : z ∈ E.s := hz.1
      have hzp : z ≠ E.p := by aesop
      have hzq : z ≠ E.q := by aesop
      have hza : z ≠ a := by aesop
      have hwS : w ∈ E.s := E.h_sealed z hzS hzp hzq w hzw
      refine ⟨hwS, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_, hw_a⟩
      · subst h
        rcases NP z hzw.symm with rfl | rfl | rfl
        · exact hzq rfl
        · exact hza rfl
        · exact hup hz.1
      · subst h
        rcases NQ z hzw.symm with rfl | rfl | rfl
        · exact hzp rfl
        · exact hza rfl
        · exact huq hz.1

  · set S0 : Set V := E.s \ {E.p, E.q}
    have ha0 : a ∈ S0 := ⟨ha_S, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hap, haq⟩⟩
    have hb0 : b ∈ S0 := ⟨hb_S, by
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      exact ⟨hbp, hbq⟩⟩
    have hp0 : E.p ∉ S0 := fun h => h.2 (Or.inl rfl)
    have hq0 : E.q ∉ S0 := fun h => h.2 (Or.inr rfl)

    have hsealed : ∀ v ∈ S0, v ≠ a → v ≠ b → ∀ w, G.Adj v w → w ∈ S0 := by
      intro v hv hva hvb w hvw
      refine ⟨E.h_sealed v hv.1 (by aesop) (by aesop) w hvw, ?_⟩
      simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
      refine ⟨fun h => ?_, fun h => ?_⟩
      · rcases NP v (h ▸ hvw.symm) with rfl | rfl | rfl <;> aesop
      · rcases NQ v (h ▸ hvw.symm) with rfl | rfl | rfl <;> aesop

    have hdeg_a : (G.induce S0).deg ⟨a, ha0⟩ = 2 := by
      refine induced_deg_of_one_exit h_min.deg_eq S0 ha0 hpa.symm hp0 (fun n hn hnS0 => ?_)
      have hnS := E.h_sealed a ha_S hap haq n hn
      by_contra hne
      have hnq : n = E.q := by
        by_contra hnq
        exact hnS0 ⟨hnS, by simp [Set.mem_insert_iff, Set.mem_singleton_iff, hne, hnq]⟩
      subst hnq
      rcases NQ a hn.symm with rfl | rfl | rfl
      · exact hap rfl
      · exact hab rfl
      · exact huq ha_S

    have hdeg_b : (G.induce S0).deg ⟨b, hb0⟩ = 2 := by
      refine induced_deg_of_one_exit h_min.deg_eq S0 hb0 hqb.symm hq0 (fun n hn hnS0 => ?_)
      have hnS := E.h_sealed b hb_S (fun h => hbp h) hbq n hn
      by_contra hne
      have hnp : n = E.p := by
        by_contra hnp
        exact hnS0 ⟨hnS, by simp [Set.mem_insert_iff, Set.mem_singleton_iff, hnp, hne]⟩
      subst hnp
      rcases NP b hn.symm with rfl | rfl | rfl
      · exact hbq rfl
      · exact hab rfl.symm
      · exact hup hb_S

    have hsize : 2 * Nat.card ↥S0 ≤ Nat.card V + 2 := by
      have hle : Nat.card ↥S0 ≤ Nat.card ↥E.s := Nat.card_mono (Set.toFinite _) Set.sdiff_subset
      have := E.h_size
      omega

    have hproper : S0 ≠ Set.univ := fun h => hp0 (h ▸ Set.mem_univ _)
    let E0 := TwoAttachmentGadget.ofSealed h_min.deg_eq S0 a b ha0 hb0 hab hproper
      hsealed hdeg_a hdeg_b hsize
    have h1 := hmin E0
    have hlt : Nat.card ↥S0 < Nat.card ↥E.s := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      exact Set.ncard_lt_ncard ⟨Set.sdiff_subset, fun h_sub => hp0 (h_sub hpS)⟩ (Set.toFinite _)
    simp only [E0, TwoAttachmentGadget.ofSealed_s] at h1
    omega

/-!
Because no_chord proves that adjacent exits are impossible, two_attachment_gadget_impossible no longer needs h_nadj_all as a hypothesis.
Use E'.no_chord directly:
-- Solved via local chord resolution and gadget enlargement:
  have h_nadj : ¬ G.Adj u_p u_q := fun hadj_u =>
    E'.no_chord h_min hBal hmin hp hq hup huq hp_uniq hq_uniq h_pq hadj_u

Remove no_chord from TwoCutReductionHypotheses. The reduction hypothesis bundle shrinks from 3 open conditions down to 2.

Remember to also drop the h_nadj_all parameter in ThreeConnectivity.lean so the signature stays aligned.
-/

/-- Chord variant of the run lemma: open. -/
@[expose] public def ChordUnbalancedFor {V : Type*} [Fintype V] (G : SimpleGraph V) : Prop :=
  ∀ (E : TwoAttachmentGadget G) {up uq : V},
    G.Adj E.p up → G.Adj E.q uq → up ∉ E.s → uq ∉ E.s →
    G.Adj up uq →
    2 * (Nat.card E.s + 2) ≤ Nat.card V + 2 →
    False

lemma TwoAttachmentGadget.no_chord
    {G : SimpleGraph V}
    (hChord: ChordUnbalancedFor G)
    (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G)
    (E : TwoAttachmentGadget G)
    (hmin : ∀ E'' : TwoAttachmentGadget G, Nat.card E.s ≤ Nat.card E''.s)
    {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (hp_uniq : ∀ a, G.Adj E.p a → a ∉ E.s → a = u_p)
    (hq_uniq : ∀ a, G.Adj E.q a → a ∉ E.s → a = u_q)
    (hadj_pq : ¬ G.Adj E.p E.q)
    (hadj_u : G.Adj u_p u_q) : False := by
  have h_ne_u : u_p ≠ u_q := hadj_u.ne

  -- 1. Identify the third neighbors of u_p and u_q outside {p, u_q} and {q, u_p}
  obtain ⟨zp, hp_zp, hzp_p, hzp_uq⟩ :=
    exists_third_nbr h_min hp.symm hadj_u (fun h => huq (h ▸ E.hp_mem))
  obtain ⟨zq, hq_zq, hzq_q, hzq_up⟩ :=
    exists_third_nbr h_min hq.symm hadj_u.symm (fun h => hup (h ▸ E.hq_mem))

  -- Neither zp nor zq can lie inside E.s without violating sealing/uniqueness
  have hzp_not_S : zp ∉ E.s := by
    intro hzp
    have hzpep : zp ≠ E.p := hzp_p
    have hzpeq : zp ≠ E.q := by
      rintro rfl
      have := hq_uniq u_p hp_zp.symm hup
      exact h_ne_u this
    exact hup (E.h_sealed zp hzp hzpep hzpeq u_p hp_zp.symm)

  have hzq_not_S : zq ∉ E.s := by
    intro hzq
    have hzqeq : zq ≠ E.q := hzq_q
    have hzqep : zq ≠ E.p := by
      rintro rfl
      have := hp_uniq u_q hq_zq.symm huq
      exact h_ne_u this.symm
    exact huq (E.h_sealed zq hzq hzqep hzqeq u_q hq_zq.symm)

  -- 2. Obtain the seed path inside E.s of length 2^j - 1
  obtain ⟨j, hj, w_in, hw_in_path, hw_in_supp, hw_in_len⟩ :=
    E.exists_seed_S h_min hadj_pq

  by_cases h_z : zp = zq
  · -- -----------------------------------------------------------------
    -- Branch A: zp = zq (triangle on {u_p, u_q, zq})
    -- -----------------------------------------------------------------
    subst h_z
    -- Path via the chord u_p ~ u_q: length 1
    let w_chord : G.Walk u_p u_q := SimpleGraph.Walk.cons hadj_u SimpleGraph.Walk.nil
    have hw_chord_path : w_chord.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp [w_chord, hadj_u.ne]
    have hw_chord_supp : ∀ x ∈ w_chord.support, x ∉ E.s := by
      intro x hx
      simp only [w_chord, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl <;> assumption

    obtain ⟨C1, hC1_cycle, hC1_len⟩ :=
      E.exists_crossing_cycle hp hq hw_in_path hw_in_supp hw_chord_path hw_chord_supp
    have hC1_len_eq : C1.length = 2 ^ j + 2 := by
      rw [hC1_len, hw_in_len]
      have : w_chord.length = 1 := rfl
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega

    -- Path via zp: length 2
    let w_tri : G.Walk u_p u_q := SimpleGraph.Walk.cons hp_zp (SimpleGraph.Walk.cons hq_zq.symm SimpleGraph.Walk.nil)
    have hw_tri_path : w_tri.IsPath := by
      rw [SimpleGraph.Walk.isPath_def]
      simp only [w_tri, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
        List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        List.nodup_nil, not_false_eq_true, and_true]
      exact ⟨⟨hp_zp.ne, h_ne_u⟩, hzp_uq⟩
    have hw_tri_supp : ∀ x ∈ w_tri.support, x ∉ E.s := by
      intro x hx
      simp only [w_tri, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil, List.mem_cons,
        List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl
      · exact hup
      · exact hzp_not_S
      · exact huq

    obtain ⟨C2, hC2_cycle, hC2_len⟩ :=
      E.exists_crossing_cycle hp hq hw_in_path hw_in_supp hw_tri_path hw_tri_supp
    have hC2_len_eq : C2.length = 2 ^ j + 3 := by
      rw [hC2_len, hw_in_len]
      have : w_tri.length = 2 := rfl
      have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
      omega

    -- Direct 3-cycle in G
    let C3 : G.Walk u_p u_p :=
      SimpleGraph.Walk.cons hadj_u (SimpleGraph.Walk.cons hq_zq (SimpleGraph.Walk.cons hp_zp.symm SimpleGraph.Walk.nil))
    have hC3_cycle : C3.IsCycle := by
      constructor
      · constructor
        · constructor
          simp only [C3, SimpleGraph.Walk.edges_cons, SimpleGraph.Walk.edges_nil,
            List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
            List.nodup_nil, not_false_eq_true, and_true, Sym2.eq_iff]
          repeat' constructor
          · intro h
            rcases h with ⟨rfl, rfl⟩
            exact h_ne_u rfl
          · exact hzq_up.symm
          · intro h
            rcases h with ⟨rfl, rfl⟩
            exact hzq_up rfl
          · intro h
            exact hzp_uq.symm h.2
          · intro h
            exact hzq_up h.2
          · exact h_ne_u.symm
        · simp [C3]
      · simp only [C3, SimpleGraph.Walk.support_cons, SimpleGraph.Walk.support_nil,
          List.tail_cons, List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
          List.nodup_nil, not_false_eq_true, and_true]
        exact ⟨⟨hzp_uq.symm, h_ne_u.symm⟩, hzq_up⟩

    have h3_in : (3 : ℕ) ∈ CycleLengths G := ⟨u_p, C3, hC3_cycle, rfl⟩
    -- Dyadic freeness and minimality contradictions:
    have h_pre := minimal_ce_no_cut_vertex G h_min hBal zp
    have h_tri_contra : False := by
      -- 1. Obtain the third neighbor w of zp outside {u_p, u_q}
      obtain ⟨w, h_zw, hw_up, hw_uq⟩ := exists_third_nbr h_min hp_zp.symm hq_zq.symm h_ne_u

      -- w cannot lie in E.s, because the only entries to E.s are E.p and E.q
      have hw_not_S : w ∉ E.s := by
        intro hwS
        by_cases hwp : w = E.p
        · subst hwp
          have h_eq := hp_uniq zp h_zw.symm hzp_not_S
          exact hzq_up h_eq
        · by_cases hwq : w = E.q
          · subst hwq
            have h_eq := hq_uniq zp h_zw.symm hzp_not_S
            exact hzp_uq h_eq
          · exact hzp_not_S (E.h_sealed w hwS hwp hwq zp h_zw.symm)

      -- 2. Define the sealed region K = E.s ∪ {u_p, u_q}
      set K : Set V := E.s ∪ {u_p, u_q}
      have hpK : E.p ∈ K := Or.inl E.hp_mem
      have hzp_not_K : zp ∉ K := by
        rintro (hzS | rfl | rfl)
        · exact hzp_not_S hzS
        · exact hzq_up rfl
        · exact hzp_uq rfl

      -- 3. zp is not a cut vertex by minimality
      have h_pre := minimal_ce_no_cut_vertex G h_min hBal zp

      -- 4. Reachability in G \ {zp}: K is sealed in G \ {zp}
      have hw_not_K : w ∉ K := by
        rintro (hwS | rfl | rfl)
        · exact hw_not_S hwS
        · exact hw_up.symm rfl
        · exact hw_uq.symm rfl

      refine hw_not_K (mem_of_preconnected_compl_singleton G zp h_pre K ?_ hpK hzp_p.symm h_zw.ne.symm)

      -- 5. Show that no edge in G \ {zp} crosses out of K
      intro a ha b hb_zp hab
      rcases ha with haS | rfl | rfl
      · -- Case a ∈ E.s
        by_cases hap : a = E.p
        · subst hap
          by_cases hbS : b ∈ E.s
          · exact Or.inl hbS
          · have hb_eq := hp_uniq b hab hbS
            subst hb_eq
            exact Or.inr (Or.inl rfl)
        · by_cases haq : a = E.q
          · subst haq
            by_cases hbS : b ∈ E.s
            · exact Or.inl hbS
            · have hb_eq := hq_uniq b hab hbS
              subst hb_eq
              exact Or.inr (Or.inr rfl)
          · exact Or.inl (E.h_sealed a haS hap haq b hab)
      · -- Case a = u_p: neighbors are E.p, u_q, and zp
        rcases nbr_of_three h_min hp.symm hadj_u hp_zp
          (fun h => huq (h ▸ E.hp_mem)) hzp_p.symm hzp_uq.symm b hab with rfl | rfl | rfl
        · exact Or.inl E.hp_mem
        · exact Or.inr (Or.inr rfl)
        · contradiction
      · -- Case a = u_q: neighbors are E.q, u_p, and zp
        rcases nbr_of_three h_min hq.symm hadj_u.symm hq_zq
          (fun h => hup (h ▸ E.hq_mem)) hzq_q.symm hzq_up.symm b hab with rfl | rfl | rfl
        · exact Or.inl E.hq_mem
        · exact Or.inr (Or.inl rfl)
        · contradiction

    exact h_tri_contra
    --exact (h_min.1.2.1 3 h3_in ⟨0, rfl⟩).elim

  · -- -----------------------------------------------------------------
    -- Branch B: zp ≠ zq (enlarged sealed component S+ = E.s ∪ {u_p, u_q})
    -- -----------------------------------------------------------------
    set S_plus : Set V := E.s ∪ {u_p, u_q}
    have h_up_plus : u_p ∈ S_plus := Or.inr (Or.inl rfl)
    have h_uq_plus : u_q ∈ S_plus := Or.inr (Or.inr rfl)

    have h_proper_plus : S_plus ≠ Set.univ := by
      intro h_univ
      have : zp ∈ S_plus := by rw [h_univ]; exact Set.mem_univ _
      rcases this with h | (rfl | rfl)
      · exact hzp_not_S h
      · exact hzp_p.symm (by aesop)
      · exact hzq_up.symm (by aesop)

    -- Interior degrees and sealing on S+
    have h_sealed_plus : ∀ v ∈ S_plus, v ≠ u_p → v ≠ u_q → ∀ w, G.Adj v w → w ∈ S_plus := by
      intro v hv hvup hvuq w hvw
      rcases hv with hvS | rfl | rfl
      · by_cases hvep : v = E.p
        · subst hvep
          by_cases hwS : w ∈ E.s
          · exact Or.inl hwS
          · have h_eq := hp_uniq w hvw hwS
            subst h_eq
            exact Or.inr (Or.inl rfl)
        · by_cases hveq : v = E.q
          · subst hveq
            by_cases hwS : w ∈ E.s
            · exact Or.inl hwS
            · have h_eq := hq_uniq w hvw hwS
              subst h_eq
              exact Or.inr (Or.inr rfl)
          · exact Or.inl (E.h_sealed v hvS hvep hveq w hvw)
      · exact (hvup rfl).elim
      · exact (hvuq rfl).elim

    have hzp_not_plus : zp ∉ S_plus := by
      rintro (h | rfl | rfl)
      · exact hzp_not_S h
      · exact hp_zp.ne rfl
      · exact hzp_uq rfl

    have hdeg_up : (G.induce S_plus).deg ⟨u_p, h_up_plus⟩ = 2 := by
      refine induced_deg_of_one_exit h_min.deg_eq S_plus h_up_plus hp_zp hzp_not_plus (fun n hn hnS => ?_)
      rcases nbr_of_three h_min hp.symm hadj_u hp_zp
        (fun h => huq (h ▸ E.hp_mem)) hzp_p.symm hzp_uq.symm n hn with rfl | rfl | rfl
      · exact (hnS (Or.inl E.hp_mem)).elim
      · exact (hnS (Or.inr (Or.inr rfl))).elim
      · rfl
    have hzq_not_plus : zq ∉ S_plus := by
      rintro (h | rfl | rfl)
      · exact hzq_not_S h
      · exact hzq_up rfl
      · exact hq_zq.ne rfl

    have hdeg_uq : (G.induce S_plus).deg ⟨u_q, h_uq_plus⟩ = 2 := by
      refine induced_deg_of_one_exit h_min.deg_eq S_plus h_uq_plus hq_zq hzq_not_plus (fun n hn hnS => ?_)
      rcases nbr_of_three h_min hq.symm hadj_u.symm hq_zq
        (fun h => hup (h ▸ E.hq_mem)) hzq_q.symm hzq_up.symm n hn with rfl | rfl | rfl
      · exact (hnS (Or.inl E.hq_mem)).elim
      · exact (hnS (Or.inr (Or.inl rfl))).elim
      · rfl

    have h_disj_plus : Disjoint E.s {u_p, u_q} := by
      rw [Set.disjoint_insert_right, Set.disjoint_singleton_right]
      exact ⟨hup, huq⟩

    have hS_card : Nat.card ↥S_plus = Nat.card ↥E.s + 2 := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq]
      rw [Set.ncard_union_eq h_disj_plus, Set.ncard_pair h_ne_u]

    have htot : Nat.card V = Nat.card ↥E.s + Nat.card ↥(E.sᶜ : Set V) := by
      rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq disjoint_compl_right]
      simp only [Set.union_compl_self, Set.ncard_univ]

    have hj_pow : 4 ≤ 2 ^ j := by
      calc
        4 = 2 ^ 2 := by rfl
        _ ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) hj

    have h_win_card : 2 ^ j ≤ Nat.card ↥E.s := by
      have h_nodup : w_in.support.Nodup := hw_in_path.support_nodup
      have h_len : w_in.support.length = 2 ^ j := by
        rw [SimpleGraph.Walk.length_support, hw_in_len]
        omega
      have h_sub : w_in.support.toFinset ⊆ E.s.toFinset := by
        intro x hx
        rw [List.mem_toFinset] at hx
        rw [Set.mem_toFinset]
        exact hw_in_supp x hx
      have h_card_finset : w_in.support.toFinset.card = 2 ^ j := by
        rw [List.toFinset_card_of_nodup h_nodup, h_len]
      have h_le := Finset.card_le_card h_sub
      rw [h_card_finset, Set.toFinset_card] at h_le
      rw [Nat.card_eq_fintype_card]
      exact h_le

    by_cases hsize_plus : 2 * Nat.card ↥S_plus ≤ Nat.card V + 2
    · exact hChord E hp hq hup huq hadj_u (by omega)
    · -- The complement gadget E_comp on S_plusᶜ has smaller size than E.s
      push Not at hsize_plus
      have hzp_T : zp ∈ (S_plusᶜ : Set V) := hzp_not_plus
      have hzq_T : zq ∈ (S_plusᶜ : Set V) := hzq_not_plus
      have hT_proper : (S_plusᶜ : Set V) ≠ Set.univ := by
        intro h
        have : u_p ∈ (S_plusᶜ : Set V) := by rw [h]; trivial
        exact this h_up_plus
      have NUP := nbr_of_three h_min hp.symm hadj_u hp_zp
        (fun h => huq (h ▸ E.hp_mem)) hzp_p.symm hzp_uq.symm
      have NUQ := nbr_of_three h_min hq.symm hadj_u.symm hq_zq
        (fun h => hup (h ▸ E.hq_mem)) hzq_q.symm hzq_up.symm
      have hsealedT : ∀ v ∈ (S_plusᶜ : Set V), v ≠ zp → v ≠ zq →
          ∀ w, G.Adj v w → w ∈ (S_plusᶜ : Set V) := by
        intro v hv hvzp hvzq w hvw hwS
        by_cases hwp : w = u_p
        · rw [hwp] at hvw
          rcases NUP v hvw.symm with h | h | h
          · exact hv (Set.mem_union_left _ (h ▸ E.hp_mem))
          · exact hv (h ▸ h_uq_plus)
          · exact hvzp h
        · by_cases hwq : w = u_q
          · rw [hwq] at hvw
            rcases NUQ v hvw.symm with h | h | h
            · exact hv (Set.mem_union_left _ (h ▸ E.hq_mem))
            · exact hv (h ▸ h_up_plus)
            · exact hvzq h
          · exact hv (h_sealed_plus w hwS hwp hwq v hvw.symm)
      have hdeg_zp : (G.induce (S_plusᶜ : Set V)).deg ⟨zp, hzp_T⟩ = 2 := by
        refine induced_deg_of_one_exit h_min.deg_eq _ hzp_T hp_zp.symm
          (fun h => h h_up_plus) ?_
        intro a ha haS
        have haS' : a ∈ S_plus := not_not.mp haS
        by_cases hau : a = u_p
        · exact hau
        · exfalso
          by_cases hauq : a = u_q
          · rw [hauq] at ha
            rcases NUQ zp ha.symm with h | h | h
            · exact hzp_not_S (h ▸ E.hq_mem)
            · exact hp_zp.ne h.symm
            · exact h_z h
          · exact hzp_not_plus (h_sealed_plus a haS' hau hauq zp ha.symm)
      have hdeg_zq : (G.induce (S_plusᶜ : Set V)).deg ⟨zq, hzq_T⟩ = 2 := by
        refine induced_deg_of_one_exit h_min.deg_eq _ hzq_T hq_zq.symm
          (fun h => h h_uq_plus) ?_
        intro a ha haS
        have haS' : a ∈ S_plus := not_not.mp haS
        by_cases hauq : a = u_q
        · exact hauq
        · exfalso
          by_cases hau : a = u_p
          · rw [hau] at ha
            rcases NUP zq ha.symm with h | h | h
            · exact hzq_not_S (h ▸ E.hp_mem)
            · exact hq_zq.ne h.symm
            · exact h_z h.symm
          · exact hzq_not_plus (h_sealed_plus a haS' hau hauq zq ha.symm)
      have htot_plus : Nat.card V = Nat.card ↥S_plus + Nat.card ↥(S_plusᶜ : Set V) := by
        rw [Nat.card_coe_set_eq, Nat.card_coe_set_eq, ← Set.ncard_union_eq disjoint_compl_right]
        simp only [Set.union_compl_self, Set.ncard_univ]
      have hsizeT : 2 * Nat.card ↥(S_plusᶜ : Set V) ≤ Nat.card V + 2 := by omega
      let E_comp := TwoAttachmentGadget.ofSealed h_min.deg_eq (S_plusᶜ : Set V) zp zq
        hzp_T hzq_T h_z hT_proper hsealedT hdeg_zp hdeg_zq hsizeT
      have h1 := hmin E_comp
      simp only [E_comp, TwoAttachmentGadget.ofSealed_s] at h1
      omega

public theorem two_attachment_gadget_impossible
    (hRun : TSideRun.{u}) {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (hBal : NoBalancedBridge G)
    (hChord : ChordUnbalancedFor G)
    (h_balanced_excluded : ∀ (E' : TwoAttachmentGadget G) (j : ℕ), 2 ≤ j →
    PathLenIn G E'.s E'.p E'.q (2 ^ j - 1) →
    (∀ i, 2 ≤ i → i < j → ¬ PathLenIn G E'.s E'.p E'.q (2 ^ i - 1)) →
    3 * 2 ^ j ≤ Nat.card (E'.sᶜ : Set V))
    (E : TwoAttachmentGadget G) :
    False := by
  obtain ⟨E', hE'⟩ := exists_minimal_gadget E
  have hP1 := E'.extP_eq_one G h_min
  have hQ1 := E'.extQ_eq_one G h_min
  obtain ⟨u_p, hp, hup, hp_uniq⟩ := E'.exists_unique_ext_neighbor_p G hP1
  obtain ⟨u_q, hq, huq, hq_uniq⟩ := E'.exists_unique_ext_neighbor_q G hQ1
  have hmin : ∀ E'' : TwoAttachmentGadget G, Nat.card E'.s ≤ Nat.card E''.s := hE'

  have h_ne : u_p ≠ u_q := fun h_eq =>
    E'.no_shared_exit h_min hBal hp hq hup huq hp_uniq hq_uniq h_eq

  have h_pq : ¬ G.Adj E'.p E'.q := fun hadj =>
    E'.no_adjacent_ports h_min hBal hmin hp hq hup huq hp_uniq hq_uniq hadj

  have h_nadj : ¬ G.Adj u_p u_q := fun hadj =>
    E'.no_chord hChord h_min hBal hE' hp hq hup huq hp_uniq hq_uniq h_pq hadj
  have hBal_excluded' := h_balanced_excluded E'

  exact two_attachment_gadget_impossible_of_run hRun h_min E' hp hq hup huq
    h_ne h_nadj h_pq h_balanced_excluded
