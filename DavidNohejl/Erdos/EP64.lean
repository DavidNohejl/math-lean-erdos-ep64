module

import Mathlib.Data.Finset.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Combinatorics.SimpleGraph.Basic
import Mathlib.Combinatorics.SimpleGraph.Finite
import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
import Mathlib.Data.Set.Basic
import Mathlib.Data.Nat.Basic

import DavidNohejl.Erdos.Basic
import DavidNohejl.Erdos.EP64.Basic
import DavidNohejl.Erdos.EP64.Walks
import DavidNohejl.Erdos.EP64.ThreeConnectivity
import DavidNohejl.Erdos.EP64.Gadget
import DavidNohejl.Erdos.EP64.ChordResolution
import DavidNohejl.Erdos.EP64.InducedDegree

namespace DavidNohejl.Erdos.EP64

open DavidNohejl.Erdos.Basic
open DavidNohejl.Erdos.EP64.Basic

-- 1. Declare V first so it is known in the scope
variable {V : Type*}

-- 2. Declare graph G and its finiteness/decidability
variable [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]


theorem erdos_gyarfas_full_conjecture
    (G : SimpleGraph V) (H : G.Subgraph) (p q : V)
    [∀ v, Fintype (G.neighborSet v)]
    [∀ v, Fintype (H.neighborSet v)]
    (h_shape : IsTwoAttachmentGadget G H p q)
    (h_ne_pl : (PathLengths G H p q).Nonempty)
    (chain : EmbeddedGadgetChain G p q)
    (h_a_eq : chain.a = sInf (PathLengths G H p q))
    (h_b_eq : chain.b = sSup (PathLengths G H p q))
    (h_C_min_in : chain.C_min ∈ CycleLengths G)
    (h_C_max_in : chain.C_max ∈ CycleLengths G)
    (h_chain_long : chain.N > chain.P) :
    ¬ AvoidsDyadic (CycleLengths G) := by
    sorry

end DavidNohejl.Erdos.EP64
