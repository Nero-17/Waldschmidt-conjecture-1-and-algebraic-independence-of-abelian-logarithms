import JMapSevenN7GraphActualOpen
import Q484.Rank.BaseReduced

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart Q484.AddGraph

namespace Q484.PackSeven
attribute [local instance] Q484.Geometry.sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem n7GraphReducedSections {I K : Type} [Field K] (A : AbelianVariety K)
    (e : A.variety.left ⟶ space I K) [IsClosedImmersion e] (a : Fin 3 → I)
    (D : Standard A e a) : _root_.IsReduced Γ(D.T.left, ⊤) := by
  obtain ⟨u, _⟩ := n7GraphActualOpen A e a D
  haveI : IsIso u.inv.left := (Over.forget _).map_isIso u.inv
  haveI : Smooth (n7Square A).hom := by
    have h : (n7Square A).hom = (Over.prodLeftIsoPullback A.variety A.variety).hom ≫
        pullback.fst A.variety.hom A.variety.hom ≫ A.variety.hom := by
      rw [← Category.assoc, Over.prodLeftIsoPullback_hom_fst, Over.w]
    rw [h]
    infer_instance
  haveI : Smooth (n7ActualObject A e a).hom := by
    change Smooth ((n7ActualOpen A e a).ι ≫ (n7Square A).hom)
    infer_instance
  haveI : Smooth D.T.hom := by
    rw [← Over.w u.inv]
    infer_instance
  haveI : AlgebraicGeometry.IsReduced D.T.left := Q484.Rank.reduced_smooth_scheme D.T.hom
  infer_instance

end Q484.PackSeven
