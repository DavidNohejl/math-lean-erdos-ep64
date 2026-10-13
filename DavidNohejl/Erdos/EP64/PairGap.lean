module

public import DavidNohejl.Erdos.Basic
public import DavidNohejl.Erdos.EP64.Basic
public import DavidNohejl.Erdos.EP64.Gadget
public import DavidNohejl.Erdos.EP64.Walks
public import Mathlib.Tactic

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open SimpleGraph

universe u

open scoped Classical

-- =====================================================================
-- 5. THE GAP IN GADGET TERMS ("lens" formulation)
--
-- PASTE THIS BLOCK INTO Gadget.lean, immediately before `end Gadget`.
-- (It must live there: it uses the non-public lemmas
--  `reducedGraphPQ_lift_cycle` and `reducedGraphPQ_cycle_to_path`.)
--
-- STATUS: written without a Lean toolchain; NOT compiled.
--
-- Vocabulary.  For a gadget E with external neighbours u_p, u_q:
--   inner lens  A = { ℓ | PathLenIn G E.s  E.p E.q ℓ }      (paths p ⇝ q in S)
--   outer lens  B = { μ | PathLenIn G E.sᶜ u_p u_q μ }       (paths u_p ⇝ u_q in T)
-- Crossing cycles have length ℓ + μ + 2 (`exists_crossing_cycle`).
-- In closure language: x = ℓ + 1 is the length of a cycle through the closure edge
-- of H_S, y = μ + 1 for H_T, and ℓ + μ + 2 = x + y.
-- =====================================================================

/-- (b) Compatibility, in project terms: in a cubic minimal counterexample, a crossing
cycle through a gadget never has power-of-two length.  So the sumset `A + B + 2`
misses the powers of two. -/
public lemma TwoAttachmentGadget.crossing_not_pow
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G) (E : TwoAttachmentGadget G)
    {u_p u_q : V} (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q)
    {ℓ μ : ℕ} (hℓ : PathLenIn G E.s E.p E.q ℓ)
    (hμ : PathLenIn G (E.sᶜ) u_p u_q μ) :
    ¬ IsPowerOfTwo (ℓ + μ + 2) := by
  obtain ⟨w_in, hin_path, hin_supp, hin_len⟩ := hℓ
  obtain ⟨w_out, hout_path, hout_supp, hout_len⟩ := hμ
  obtain ⟨C, hC, hClen⟩ :=
    E.exists_crossing_cycle hp hq hin_path hin_supp hout_path (fun x hx => hout_supp x hx)
  have hmem : C.length ∈ CycleLengths G := ⟨E.p, C, hC, rfl⟩
  rw [hClen, hin_len, hout_len] at hmem
  exact h_min.1.2.1 _ hmem

/-- (a, T-side) The T-closure `reducedGraphPQ` is *e-critical* with respect to the
synthetic edge: every cycle of power-of-two length passes through it.  (Minimality of `G`
makes the closure have a dyadic cycle; this says all of them use the synthetic edge.) -/
public lemma TwoAttachmentGadget.reducedGraphPQ_critical
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G) (E : TwoAttachmentGadget G)
    {u_p u_q : V} (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) (hne : u_p ≠ u_q)
    {v : E.RemainderPQ}
    (C : (E.reducedGraphPQ u_p u_q hup huq hne).Walk v v) (hC : C.IsCycle)
    (hpow : IsPowerOfTwo C.length) :
    s((⟨u_p, hup⟩ : E.RemainderPQ), (⟨u_q, huq⟩ : E.RemainderPQ)) ∈ C.edges := by
  by_contra h_no
  exact h_min.1.2.1 _ (E.reducedGraphPQ_lift_cycle G hup huq hne C hC h_no) hpow

/-- (public wrapper) A closure cycle through the synthetic edge, of length `x`, gives a
`u_p`–`u_q` path of length `x - 1` in `Sᶜ`: `x - 1 ∈ B`. -/
public lemma TwoAttachmentGadget.outerLens_of_closure_cycle
    {V : Type u} [Fintype V] {G : SimpleGraph V} (E : TwoAttachmentGadget G)
    {u_p u_q : V} (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) (hne : u_p ≠ u_q)
    {v : E.RemainderPQ}
    (C : (E.reducedGraphPQ u_p u_q hup huq hne).Walk v v) (hC : C.IsCycle)
    (hyes : s((⟨u_p, hup⟩ : E.RemainderPQ), (⟨u_q, huq⟩ : E.RemainderPQ)) ∈ C.edges) :
    PathLenIn G (E.sᶜ) u_p u_q (C.length - 1) :=
  E.reducedGraphPQ_cycle_to_path G hup huq hne C hC hyes

/-- The two seeds give a crossing length `2^j + 2^k`. -/
public lemma seed_lens_sum (j k : ℕ) : (2 ^ j - 1) + (2 ^ k - 1) + 2 = 2 ^ j + 2 ^ k := by
  have hj : 1 ≤ 2 ^ j := Nat.one_le_two_pow
  have hk : 1 ≤ 2 ^ k := Nat.one_le_two_pow
  omega

/-- **The gap, in gadget terms.**  In a cubic minimal counterexample, every gadget has an
inner length `ℓ` and an outer length `μ` with `ℓ + μ + 2` a power of two.

By `crossing_not_pow` this is exactly what must fail, so `LensGap` is *equivalent to the
non-existence of gadgets* (given `gadget_impossible_of_lensGap` below).  The seeds
(`exists_seed_S`, `exists_seed_T`) give `ℓ₀ = 2^j - 1 ∈ A`, `μ₀ = 2^k - 1 ∈ B` with
`ℓ₀ + μ₀ + 2 = 2^j + 2^k` (`seed_lens_sum`), a power of two only when `j = k`; so the
open content is a *second* length on one side. -/
@[expose] public def LensGap : Prop :=
  ∀ {V : Type u} [Fintype V] {G : SimpleGraph V}, IsCubicMinimalCounterExample G →
    ∀ (E : TwoAttachmentGadget G) {u_p u_q : V},
      G.Adj E.p u_p → G.Adj E.q u_q → u_p ∉ E.s → u_q ∉ E.s →
      ∃ ℓ μ : ℕ, PathLenIn G E.s E.p E.q ℓ ∧ PathLenIn G (E.sᶜ) u_p u_q μ ∧
        IsPowerOfTwo (ℓ + μ + 2)

/-- `LensGap` closes the gadget impossibility. -/
public theorem gadget_impossible_of_lensGap (hgap : LensGap.{u})
    {V : Type u} [Fintype V] {G : SimpleGraph V}
    (h_min : IsCubicMinimalCounterExample G) (E : TwoAttachmentGadget G)
    {u_p u_q : V} (hp : G.Adj E.p u_p) (hq : G.Adj E.q u_q)
    (hup : u_p ∉ E.s) (huq : u_q ∉ E.s) : False := by
  obtain ⟨ℓ, μ, hℓ, hμ, hpow⟩ := hgap h_min E hp hq hup huq
  exact E.crossing_not_pow h_min hp hq hℓ hμ hpow
