/-
 This file contains unproven, work in progress experiments
-/

import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic
open scoped Classical

variable {V : Type*} [Fintype V] [DecidableEq V]
variable (G : SimpleGraph V) (u v : V)


/-- Macro-cycle density: chaining gadgets forces all intermediate even cycle lengths to exist. -/
lemma macro_cycle_density {G : SimpleGraph V} {p q : V}
    (chain : EmbeddedGadgetChain G p q)
    (h_min : chain.C_min ∈ cycle_lengths G)
    (h_max : chain.C_max ∈ cycle_lengths G) :
    ∀ x, chain.C_min ≤ x ∧ x ≤ chain.C_max ∧ Even x → x ∈ cycle_lengths G := by
  intro x ⟨hx_min, hx_max, hx_even⟩
  set k := (x - chain.C_min) / 2

  have h_intermediate_achievable : ∀ m, m ≤ chain.N → (chain.C_min + 2 * m ≤ chain.C_max) →
      (chain.C_min + 2 * m ∈ cycle_lengths G) := by
    intro m
    induction m with
    | zero =>
      intro _ _
      simpa using h_min
    | succ m ih =>
      intro hm_le h_bound
      sorry

  have hk_bound : chain.C_min + 2 * k ≤ chain.C_max := by
    have h_div_le : 2 * k ≤ x - chain.C_min := by
      dsimp [k]
      have := Nat.div_mul_le_self (x - chain.C_min) 2
      omega
    omega

  have hk_le_N : k ≤ chain.N := by
    sorry

  have h_target := h_intermediate_achievable k hk_le_N hk_bound

  have h_eq_x : chain.C_min + 2 * k = x := by
    sorry

  rw [h_eq_x] at h_target
  exact h_target

lemma degree_three_bounds_bare_paths
    (G : SimpleGraph V) (p q : V)
    (h_deg : ∀ v, G.degree v ≥ 3)
    (chain : EmbeddedGadgetChain G p q) :
    chain.N > chain.P := by
  sorry

/-- Direct test of the graph axiom. -/
theorem proof_step
    (G : SimpleGraph V) (p q : V)
    (h_deg : ∀ v, G.degree v ≥ 3)
    (chain : EmbeddedGadgetChain G p q) :
    chain.N > chain.P := by
  exact degree_three_bounds_bare_paths G p q h_deg chain


/-
  cleaner alternative to exists_internal_path_length_matching_ext1_ext1, but no clue how to proceed
-/
theorem dyadic_cycle_survives_edge_deletion
    (h_conn : G.Connected) (h_cubic : DegreeThree G)
    {u v : V} (h_adj : G.Adj u v)
    (h_dyadic : ∃ n ∈ cycle_lengths G, IsPowerOfTwo n) :
    ∃ n ∈ cycle_lengths (G.deleteEdges {s(u, v)}), IsPowerOfTwo n := by
  sorry
