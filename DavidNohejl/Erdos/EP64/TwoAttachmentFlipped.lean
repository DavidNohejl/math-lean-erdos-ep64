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
public import DavidNohejl.Erdos.EP64.Walks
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
    (h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty)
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

/-- (ROUTINE) A `p`–`q` path in `S`, the two cut edges, and a `u_p`–`u_q` path in `Sᶜ`
glue to a cycle of length `ℓ + μ + 2`. -/
public lemma TwoAttachmentGadget.exists_crossing_cycle
    {G : SimpleGraph V} (E : TwoAttachmentGadget G) {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    {ℓ μ : ℕ} (hS : PathLenIn G E.s E.p E.q ℓ) (hT : PathLenIn G (E.sᶜ) u_p u_q μ) :
    ℓ + μ + 2 ∈ CycleLengths G := by
  sorry -- ROUTINE: build p ⟶ q → u_q ⟶(rev) u_p → p, IsCycle via disjoint supports

/-! ### 4. Main theorem, conditional on TSideRun -/

/-- Pick a gadget of minimal size.  (ROUTINE: well-ordering on `Nat.card E.s`.) -/
public lemma exists_minimal_gadget
    {G : SimpleGraph V} (E : TwoAttachmentGadget G) :
    ∃ E' : TwoAttachmentGadget G, (E'.s \ {E'.p, E'.q}).Nonempty →
      ∀ E'' : TwoAttachmentGadget G, Nat.card E'.s ≤ Nat.card E''.s := by
  sorry -- ROUTINE (needs care: nonemptiness is not preserved; see notes)

public theorem two_attachment_gadget_impossible_of_run
    (hRun : TSideRun.{u})
    {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G)
    (E : TwoAttachmentGadget G)
    (h_int_nonempty : (E.s \ {E.p, E.q}).Nonempty)
    {u_p u_q : V}
    (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q) (hup : u_p ∉ E.s) (huq : u_q ∉ E.s)
    (h_ne : u_p ≠ u_q) (h_nadj : ¬ G.Adj u_p u_q) (h_pq : ¬ G.Adj E.p E.q)
    (h_balanced_excluded :
      ∀ j, 2 ≤ j → PathLenIn G E.s E.p E.q (2 ^ j - 1) →
        3 * 2 ^ j ≤ Nat.card (E.sᶜ : Set V)) :
    False := by
  obtain ⟨j, hj, hseed⟩ := TwoAttachmentGadget.exists_seed_S h_min E h_int_nonempty h_pq
  obtain ⟨μ, hT, hpow⟩ :=
   hRun G h_min.2 E j hp hq hup huq h_ne h_nadj h_pq hseed hj
    (h_balanced_excluded j hj hseed) h_min.1.2.1
  have hcyc := E.exists_crossing_cycle hp hq hup huq hseed hT
  have : (2 ^ j - 1) + μ + 2 = μ + 2 ^ j + 1 := by
    have : 1 ≤ 2 ^ j := Nat.one_le_two_pow
    omega
  rw [this] at hcyc
  exact h_min.1.2.1 _ hcyc hpow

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
