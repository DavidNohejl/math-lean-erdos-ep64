module

public import DavidNohejl.Erdos.Basic
public import Mathlib.Combinatorics.SimpleGraph.Basic
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Combinatorics.SimpleGraph.Trails
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

namespace DavidNohejl.Erdos.EP64.Basic

open SimpleGraph
open DavidNohejl.Erdos.Basic

-- 1. Declare the universe level explicitly
universe u

open scoped Classical

/- Let G be a finite, simple graph on vertex set V,
   where we can measure cardinality |V| for size-based
   minimal counterexample reductions. -/
variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V)

/-- `G` (on vertex type `V`) is a vertex-minimal general counterexample to Erdős–Gyárfás:
    it has min degree ≥ 3, its cycle spectrum avoids every power of two,
    and no graph on a *strictly smaller* `Fintype` vertex type with min
    degree ≥ 3 also avoids every power of two. -/
public abbrev IsMinimalCounterExample : Prop :=
  MinDegreeThree G ∧
  AvoidsDyadic (CycleLengths G) ∧
  ∀ (W : Type u) [Fintype W] (G' : SimpleGraph W),
    Fintype.card W < Fintype.card V →
    MinDegreeThree G' →
    ¬ AvoidsDyadic (CycleLengths G')

public abbrev IsCubicMinimalCounterExample (G : SimpleGraph V) : Prop :=
  IsMinimalCounterExample G ∧ DegreeThree G

namespace IsCubicMinimalCounterExample

variable {G : SimpleGraph V}

/-- Every vertex of a cubic minimal counterexample has degree exactly 3. -/
public theorem deg_eq (h : IsCubicMinimalCounterExample G) (v : V) : G.deg v = 3 :=
  h.2 v

/-- Card of the neighbor set, which is what the `Equiv.sumCompl` arguments need. -/
public theorem card_neighborSet_eq (h : IsCubicMinimalCounterExample G) (v : V)
    [Fintype (G.neighborSet v)] : Fintype.card (G.neighborSet v) = 3 := by
  rw [Fintype.card_eq_nat_card]; exact h.deg_eq v

end IsCubicMinimalCounterExample

/-- A prime cycle formed by gluing two internally disjoint paths between p and q. -/
public structure PrimeCycle {V : Type*} (G : SimpleGraph V) (p q : V) where
  w_min : G.Walk p q
  w_max : G.Walk p q
  hp_min : w_min.IsPath
  hp_max : w_max.IsPath

  -- The paths must only intersect at their absolute endpoints
  h_disjoint : ∀ x ∈ w_min.support, x ∈ w_max.support → x = p ∨ x = q

  -- A valid cycle must have length at least 3 to avoid degenerate backtracking
  h_length : w_min.length + w_max.length ≥ 3


-- =====================================================================
-- 2. LEMMA 0.1 ANALOGUE: PROPER INDUCED SUBGRAPHS HAVE LOW DEGREE SOMEWHERE
-- =====================================================================

section LemmaZeroOne

variable {V : Type u}
variable (G : SimpleGraph V)

/-- The induced-subgraph embedding `G.induce s ↪g G`, built directly from
    the definition of `induce`. -/
@[expose]
public def induceEmbedding (s : Set V) : (G.induce s) ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by intro a b; rfl

/-- Every cycle length realized inside the induced subgraph on `s` is also
    realized in `G` itself: cycles are preserved (and hence their lengths)
    under the injective graph embedding `G.induce s ↪g G`. -/
public theorem cycle_lengths_induce_subset (s : Set V) :
    CycleLengths (G.induce s) ⊆ CycleLengths G := by

  rintro n ⟨v, w, hw, hlen⟩
  refine ⟨(induceEmbedding G s) v, (Walk.map (induceEmbedding G s).toHom w), ?_, ?_⟩
  · exact hw.map (induceEmbedding G s).injective
  · rw [SimpleGraph.Walk.length_map, hlen]

/-- In a cubic minimal counterexample, any proper induced subgraph has a vertex
    of degree at most 2. -/
public theorem minimal_ce_proper_induced_low_degree [Fintype V]
    (h_min : IsCubicMinimalCounterExample G) (s : Set V)
    (h_proper : s ≠ Set.univ) :
    ∃ v : s, (G.induce s).deg v ≤ 2 := by
  by_contra h_all_deg3
  push Not at h_all_deg3

  obtain ⟨⟨_, h_avoids, h_minimal⟩, -⟩ := h_min

  have h_card_lt : Fintype.card s < Fintype.card V := by
    have h_ssubset : s ⊂ Set.univ :=
      Set.ssubset_iff_subset_ne.mpr ⟨Set.subset_univ s, h_proper⟩
    simpa using Set.card_lt_card h_ssubset

  have h_deg3 : MinDegreeThree (G.induce s) := by
    intro v
    have hv : 2 < (G.induce s).deg v := h_all_deg3 v
    omega

  have h_avoids_induce : AvoidsDyadic (CycleLengths (G.induce s)) :=
    fun n hn => h_avoids n (cycle_lengths_induce_subset G s hn)

  exact h_minimal s (G.induce s) h_card_lt h_deg3 h_avoids_induce

end LemmaZeroOne

/-- If a vertex `a ∈ C` has degree 2 in `G.induce C`, then `C \ {a, b}` is nonempty
    for any vertex `b`. (Since `a` has 2 distinct neighbors in `C`, at most one can be `b`). -/
public lemma nonempty_interior_of_deg_two {V : Type*} {G : SimpleGraph V} [Fintype V]
    (C : Set V) {a b : V} (ha : a ∈ C)
    (h2 : (G.induce C).deg ⟨a, ha⟩ = 2) :
    (C \ {a, b}).Nonempty := by
  let center : C := ⟨a, ha⟩
  have h_card : ((G.induce C).neighborSet center).ncard = 2 := h2

  obtain ⟨u, hu_adj, w, hw_adj, huw_ne⟩ :
      ∃ u ∈ (G.induce C).neighborSet center, ∃ w ∈ (G.induce C).neighborSet center, u ≠ w := by
    have h_ge : 2 ≤ ((G.induce C).neighborSet center).ncard := by rw [h_card]
    exact Set.one_lt_ncard_iff_nontrivial.mp h_ge
  have hu_ne_center : u ≠ center := (SimpleGraph.ne_of_adj (G.induce C) hu_adj).symm
  have hw_ne_center : w ≠ center := (SimpleGraph.ne_of_adj (G.induce C) hw_adj).symm
  have hu_ne_a : (u : V) ≠ a := fun h => hu_ne_center (Subtype.ext h)
  have hw_ne_a : (w : V) ≠ a := fun h => hw_ne_center (Subtype.ext h)
  have huw_val_ne : (u : V) ≠ (w : V) := fun h => huw_ne (Subtype.ext h)
  by_cases hu_eq_b : (u : V) = b
  · refine ⟨w.1, w.2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hw_ne_a, fun h => huw_val_ne (hu_eq_b.trans h.symm)⟩
  · refine ⟨u.1, u.2, ?_⟩
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff, not_or]
    exact ⟨hu_ne_a, hu_eq_b⟩

/-- `ℓ` is the length of a path from `a` to `b` in `G` all of whose vertices lie in `s`. --/
@[expose]
public def PathLenIn {V : Type*} (G : SimpleGraph V) (s : Set V) (a b : V) (ℓ : ℕ) : Prop :=
  ∃ w : G.Walk a b, w.IsPath ∧ (∀ x ∈ w.support, x ∈ s) ∧ w.length = ℓ


end DavidNohejl.Erdos.EP64.Basic
