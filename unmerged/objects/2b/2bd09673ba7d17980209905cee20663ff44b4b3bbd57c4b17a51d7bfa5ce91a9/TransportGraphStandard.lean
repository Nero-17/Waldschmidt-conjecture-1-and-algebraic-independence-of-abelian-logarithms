import Q484.CrystalFull.TransportGraphExplicit
import Q484.CrystalFull.TransportStandardEmbedding

namespace Q484.Crystal
open WeierstrassCurve.Affine Q484.CrystalFull
universe u
variable {L : Type u} [Field L] [DecidableEq L] [IsAlgClosed L] [Infinite L]
  (E : WeierstrassCurve L) [E.IsElliptic]
  [DecidableEq E.toAffine.FunctionField] (A : TraceAtlas E.toAffine)
  (a : AddMonoid.End E.toAffine.Point) (T : Bool × Bool → MvPolynomial Bool L)
  (ga : represents E T a)
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true

include A in
theorem transport_atlas_y_ne : traceGenericY E.toAffine ≠ 0 := by
  intro h
  have oy := A.oy
  rw [h,map_zero,HahnSeries.order_zero] at oy
  omega

noncomputable def transportRepresentedEmbedded (ga : represents E T a) :
    let X := traceGenericX E.toAffine
    let Y := traceGenericY E.toAffine
    let R := Algebra.adjoin L ({X,Y} : Set E.toAffine.FunctionField)
    let C := Algebra.adjoin L ({X/Y,Y⁻¹} : Set E.toAffine.FunctionField)
    Module.End L (transportSubH1 R C) :=
  (transport_graph_explicit E A a T ga).choose_spec.choose

noncomputable def transportRepresentedPull (ga : represents E T a) : Module.End L (transportH1 E) :=
  let ι := transportStandardEmbedding E (transport_atlas_y_ne E A)
  ι.symm.toLinearMap.comp ((transportRepresentedEmbedded E A a T ga).comp ι.toLinearMap)

include ga in
theorem transport_graph_standard (w : transportH1 E) :
    let ι := transportStandardEmbedding E (transport_atlas_y_ne E A)
    ι (transportRepresentedPull E A a T ga w) = transportRepresentedEmbedded E A a T ga (ι w) := by
  intro ι
  exact ι.apply_symm_apply (transportRepresentedEmbedded E A a T ga (ι w))

end Q484.Crystal
