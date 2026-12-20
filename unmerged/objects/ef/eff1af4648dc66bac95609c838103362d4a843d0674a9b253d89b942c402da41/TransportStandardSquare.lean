import Q484.CrystalFull.TransportGraphStandard

namespace Q484.Crystal
universe u
variable {L : Type u} [Field L]
set_option maxHeartbeats 1500000

noncomputable abbrev transportEmbeddedH1 (E : WeierstrassCurve L) :=
  let X := traceGenericX E.toAffine
  let Y := traceGenericY E.toAffine
  transportSubH1 (Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField))
    (Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField))

theorem transport_standard_comp (E : WeierstrassCurve L) (ny : traceGenericY E.toAffine ≠ 0)
    (F G : Module.End L (transportEmbeddedH1 E)) :
    transportStandardPull E ny (F.comp G) =
      (transportStandardPull E ny F).comp (transportStandardPull E ny G) := by
  apply LinearMap.ext
  intro w
  apply (transportStandardEmbedding E ny).injective
  rw [LinearMap.comp_apply,transport_graph_standard E ny,transport_graph_standard E ny,
    transport_graph_standard E ny,LinearMap.comp_apply]

theorem transport_standard_square (E D : WeierstrassCurve L)
    (ny : traceGenericY E.toAffine ≠ 0) (nz : traceGenericY D.toAffine ≠ 0)
    (F : Module.End L (transportEmbeddedH1 E)) (G : Module.End L (transportEmbeddedH1 D))
    (m : transportH1 E →ₗ[L] transportH1 D)
    (n : transportEmbeddedH1 E →ₗ[L] transportEmbeddedH1 D)
    (hm : ∀ w, transportStandardEmbedding D nz (m w) = n (transportStandardEmbedding E ny w))
    (hn : ∀ v, G (n v) = n (F v)) :
    (transportStandardPull D nz G).comp m = m.comp (transportStandardPull E ny F) := by
  apply LinearMap.ext
  intro w
  apply (transportStandardEmbedding D nz).injective
  rw [LinearMap.comp_apply,LinearMap.comp_apply,transport_graph_standard D nz,hm,hm,
    transport_graph_standard E ny,hn]

end Q484.Crystal
