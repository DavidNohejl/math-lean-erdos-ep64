/-
  SKELETON, NOT COMPILED (no Lean toolchain in this session).
  Flipped orientation for `two_attachment_gadget_impossible`.

  Seed comes from the SMALL side S = E.s (closure S + pq), the match is found inside
  the LARGE side T = E.sᶜ (u_p – u_q paths).  The only mathematical gap is the
  hypothesis `TSideRun` (the run lemma on the T side).  The routine lemmas are marked
  `sorry -- ROUTINE`; they are expected to be provable with the existing machinery.

  Names taken from the existing file: TwoAttachmentGadget (fields s p q hp_mem hq_mem
  h_ne h_proper h_deg_p h_deg_q h_deg_rest h_sealed h_size), CycleLengths, IsPowerOfTwo,
  IsCubicMinimalCounterExample (= IsMinimalCounterExample G ∧ DegreeThree G; h_min.1.2.1 :
  AvoidsDyadic (CycleLengths G), applied as `h_min.1.2.1 L hL : ¬ IsPowerOfTwo L`).
-/
module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.GadgetImpossible
public import DavidNohejl.Erdos.EP64.Walks
public import DavidNohejl.Erdos.EP64.ExistSeed
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open scoped Classical

universe u
variable {V : Type u} [Fintype V]

/-! ### Path-length predicates -/

/-- `ℓ` is the length of a path from `a` to `b` in `G` all of whose vertices lie in `s`. -/
public def PathLenIn (G : SimpleGraph V) (s : Set V) (a b : V) (ℓ : ℕ) : Prop :=
  ∃ w : G.Walk a b, w.IsPath ∧ (∀ x ∈ w.support, x ∈ s) ∧ w.length = ℓ

/-! ### 1. Seed on the S side -/

/-- (ROUTINE, uses closure) If the gadget side `S` closed by the edge `pq` is a smaller
min-degree-3 graph, minimality gives a dyadic cycle in it; it must use `pq`, so there is a
`p`–`q` path inside `S` of length `2^j - 1`, with `j ≥ 2`. -/
public lemma TwoAttachmentGadget.exists_seed_S
    {G : SimpleGraph V} (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)

    (h_not_adj : ¬ G.Adj E.p E.q) :
    ∃ j, 2 ≤ j ∧ PathLenIn G E.s E.p E.q (2 ^ j - 1) := by
  sorry -- ROUTINE: closure lemma (new, S side), see notes

/-! ### 2. The one hypothesis: run lemma on the T side -/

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

end DavidNohejl.Erdos.EP64
