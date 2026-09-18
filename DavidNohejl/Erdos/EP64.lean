import DavidNohejl.Erdos.Basic


namespace DavidNohejl.Erdos.EP64

theorem erdos_gyarfas_full_conjecture
    (G : SimpleGraph V) (H : G.Subgraph) (p q : V)
    [∀ v, Fintype (G.neighborSet v)]
    [∀ v, Fintype (H.neighborSet v)]
    (h_shape : IsTwoAttachmentGadget G H p q)
    (h_ne_pl : (PathLengths G H p q).Nonempty)
    (chain : EmbeddedGadgetChain G p q)
    (h_a_eq : chain.a = sInf (PathLengths G H p q))
    (h_b_eq : chain.b = sSup (PathLengths G H p q))
    (h_C_min_in : chain.C_min ∈ cycle_lengths G)
    (h_C_max_in : chain.C_max ∈ cycle_lengths G)
    (h_chain_long : chain.N > chain.P) :
    ¬ AvoidsDyadic (cycle_lengths G) := by
    sorry

end DavidNohejl.Erdos.EP64
