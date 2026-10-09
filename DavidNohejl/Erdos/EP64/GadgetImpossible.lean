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

public theorem two_attachment_gadget_impossible_of_run
    (hRun : TSideRun.{u})
    {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (h_ne : u_p ≠ u_q) (h_nadj : ¬ G.Adj u_p u_q) (h_pq : ¬ G.Adj E.p E.q)
    (h_balanced_excluded :
      ∀ j, 2 ≤ j → PathLenIn G E.s E.p E.q (2 ^ j - 1) →
        3 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V)) :
    False := by
  have h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty :=
    nonempty_interior_of_deg_two E.s E.hp_mem E.h_deg_p
  obtain ⟨j, hj, hseed⟩ := TwoAttachmentGadget.exists_seed_S h_min E h_pq
  obtain ⟨μ, hT, hpow⟩ :=
   hRun G h_min.2 E j hp hq hup huq h_ne h_nadj h_pq hseed hj
    (h_balanced_excluded j hj hseed) h_min.1.2.1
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
    (e.g. use the T-side seed, or the old orientation).  Kept as a hypothesis, not a sorry.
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

public theorem two_attachment_gadget_impossible
    (hRun : TSideRun.{u}) {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G) : False := by
  obtain ⟨E', hE'⟩ := exists_minimal_gadget E
  have hP1 := E'.extP_eq_one G h_min
  have hQ1 := E'.extQ_eq_one G h_min
  obtain ⟨u_p, hp, hup, -⟩ := E'.exists_unique_ext_neighbor_p G hP1
  obtain ⟨u_q, hq, huq, -⟩ := E'.exists_unique_ext_neighbor_q G hQ1
  -- TODO side cases: h_ne (u_p ≠ u_q), h_nadj (¬ G.Adj u_p u_q), h_pq (¬ G.Adj p q),
  --                  h_balanced_excluded
  exact two_attachment_gadget_impossible_of_run hRun h_min E' hp hq hup huq
    sorry sorry sorry sorry -- h_ne h_nadj h_pq h_bal

/-!

TODO:
- refactor this so instead of two_attachment_gadget_impossible, two_attachment_gadget_impossible_of_run is used
- OPEN mathematics: TSideRun hypothesis, balanced case, and three cases handled in current version:
   1) u_p = u_q (the shift-2 branch, around line 141). In the flip the T path has length 0, so the crossing cycle has length 2^j + 1, which is never a power of 2. This case needs another argument.
   2) A chord G.Adj u_p u_q (the shift-3 branch, around line 213).
   3) p adjacent to q.

After the refactor, most of this file can be archived, except isCycle_append_reverse
After the refactor, whole proof becomes fully resolved, CONDITIONAL ON HYPOTHESIS TSideRun

TSideRun is not as complex as the general Erdős–Gyárfás conjecture
because you are armed with the global minimality and cubic structure of $G$.
 However, mathematically it is the core inductive bridge of the proof:
  it reduces the global non-existence of dyadic cycles to an arithmetic path-length
   density statement in cubic 2-port networks
!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!!
--/
