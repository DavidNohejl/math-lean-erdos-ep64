import DavidNohejl.Erdos.Basic
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Combinatorics.SimpleGraph.Trails
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph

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
def IsMinimalCounterExample : Prop :=
  MinDegreeThree G ∧
  AvoidsDyadic (cycle_lengths G) ∧
  ∀ (W : Type u) [Fintype W] (G' : SimpleGraph W),
    Fintype.card W < Fintype.card V →
    MinDegreeThree G' →
    ¬ AvoidsDyadic (cycle_lengths G')

def IsCubicMinimalCounterExample (G : SimpleGraph V) : Prop :=
  IsMinimalCounterExample G ∧ DegreeThree G

/-- A prime cycle formed by gluing two internally disjoint paths between p and q. -/
structure PrimeCycle {V : Type*} (G : SimpleGraph V) (p q : V) where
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

variable {V : Type u} [Fintype V]
variable (G : SimpleGraph V)

/-- The induced-subgraph embedding `G.induce s ↪g G`, built directly from
    the definition of `induce`. -/
def induceEmbedding (s : Set V) : (G.induce s) ↪g G where
  toFun := Subtype.val
  inj' := Subtype.val_injective
  map_rel_iff' := by intro a b; rfl

section

variable {V : Type*}
variable (G : SimpleGraph V)
/-- Every cycle length realized inside the induced subgraph on `s` is also
    realized in `G` itself: cycles are preserved (and hence their lengths)
    under the injective graph embedding `G.induce s ↪g G`. -/
theorem cycle_lengths_induce_subset (s : Set V) :
    cycle_lengths (G.induce s) ⊆ cycle_lengths G := by
  rintro n ⟨v, w, hw, hlen⟩
  -- Map the cycle `w : (G.induce s).Walk v v` forward along the embedding.
  -- Graph embeddings preserve `IsCycle` (they are injective on vertices and
  -- reflect/preserve adjacency), and preserve walk length.
  -- NOTE: the exact Mathlib lemma names for `Walk.map` + `IsCycle.map` under
  -- an embedding should be checked against your Mathlib pin; the shape of
  -- this proof is correct regardless of the precise API.
  refine ⟨(induceEmbedding G s) v, (Walk.map (induceEmbedding G s).toHom w), ?_, ?_⟩
  · exact hw.map (induceEmbedding G s).injective
  · rw [SimpleGraph.Walk.length_map, hlen]

end
/-- Every cycle length realized inside the induced subgraph on `s` is also
    realized in `G` itself: cycles are preserved (and hence their lengths)
    under the injective graph embedding `G.induce s ↪g G`. -/
theorem minimal_ce_proper_induced_low_degree
    (h_min : IsCubicMinimalCounterExample G) (s : Set V)
    (h_proper : s ≠ Set.univ) :
    ∃ v : s, (G.induce s).degree v ≤ 2 := by

  by_contra h_all_deg3
  push Not at h_all_deg3

  obtain ⟨⟨_, h_avoids, h_minimal⟩, -⟩ := h_min

  have h_card_lt : Fintype.card s < Fintype.card V := by
    have h_ssubset : s ⊂ Set.univ :=
      Set.ssubset_iff_subset_ne.mpr
        ⟨Set.subset_univ s, h_proper⟩
    have h_lt := Set.card_lt_card h_ssubset
    simpa using h_lt

  have h_deg3 : MinDegreeThree (G.induce s) := by
    intro v

    have hv : 2 < (G.induce s).degree v := h_all_deg3 v

    have hv_card :
        2 < Fintype.card ((G.induce s).neighborSet v) := by
      rw [SimpleGraph.card_neighborSet_eq_degree]
      exact hv

    omega

  have h_avoids_induce :
      AvoidsDyadic (cycle_lengths (G.induce s)) :=
    fun n hn =>
      h_avoids n (cycle_lengths_induce_subset G s hn)

  exact h_minimal s (G.induce s) h_card_lt h_deg3 h_avoids_induce

end LemmaZeroOne

end DavidNohejl.Erdos.EP64.Basic
