import Q484.CrystalFull.TransportGraphExplicit
import Q484.CrystalFull.TransportStandardEmbedding

namespace Q484.Crystal
universe u
variable {L : Type u} [Field L]
set_option maxHeartbeats 1800000

noncomputable def transportStandardPull (E : WeierstrassCurve L)
    (ny : traceGenericY E.toAffine ≠ 0) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    Module.End L (transportSubH1 R C) → Module.End L (transportH1 E) :=
  fun F =>
    let ι := transportStandardEmbedding E ny
    ι.symm.toLinearMap.comp (F.comp ι.toLinearMap)

theorem transport_graph_standard (E : WeierstrassCurve L)
    (ny : traceGenericY E.toAffine ≠ 0) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    let ι := transportStandardEmbedding E ny
    ∀ (F : Module.End L (transportSubH1 R C)) (w : transportH1 E),
      ι (transportStandardPull E ny F w) = F (ι w) := by
  intro X Y R C ι F w
  exact ι.apply_symm_apply (F (ι w))

theorem transport_graph_descent (E : WeierstrassCurve L)
    (ny : traceGenericY E.toAffine ≠ 0) {D : Type u} :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    let ι := transportStandardEmbedding E ny
    ∀ {P : D → Module.End L (transportSubH1 R C) → Prop},
      (∃ p F, P p F) → ∃ (p : D) (F : Module.End L (transportSubH1 R C))
        (G : Module.End L (transportH1 E)), P p F ∧ ∀ w, ι (G w) = F (ι w) := by
  intro X Y R C ι P H
  obtain ⟨p,F,h⟩ := H
  exact ⟨p,F,transportStandardPull E ny F,h,transport_graph_standard E ny F⟩

end Q484.Crystal
