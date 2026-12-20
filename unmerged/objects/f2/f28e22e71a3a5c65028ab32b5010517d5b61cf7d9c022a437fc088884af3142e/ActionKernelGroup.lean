import Q484.HeightFull.ActionKernel
import Q484.JointCrystal.CurveTorusMultiplication

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open IntegralTorus Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

variable {K : Type} [Field K] {S B : Over (Spec (.of K))} [GrpObj S] [GrpObj B]
    (f : S ⟶ B) (e : schemeTorus K Unit ≅ pullback f (1 : Over.mk (𝟙 _) ⟶ B))

/-- Use the same coordinate Hopf algebra as the geometric curve construction. -/
def actionKernelComult (K : Type) [Field K] [GrpObj (Q484.Mixed.schemeTorus K Unit)] : Prop :=
  Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit
      (fun _ => curveUniversalUnits K true * curveUniversalUnits K false) =
  Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit (fun _ => curveUniversalUnits K true) *
  Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit (fun _ => curveUniversalUnits K false)

theorem actionKernelLaw_of_group [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ S from actionKernelIncl f e)]
    (comult : actionKernelComult K) : actionKernelLaw f e := by
  let incl : Q484.Mixed.schemeTorus K Unit ⟶ S := actionKernelIncl f e
  let x := curveUniversalUnits K true
  let y := curveUniversalUnits K false
  change Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit (fun _ => x*y) ≫ incl =
    (Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit (fun _ => x) ≫ incl) *
    (Q484.Mixed.schemeTorusPoints K (Q484.Mixed.torusRing K Bool) Unit (fun _ => y) ≫ incl)
  rw [curve_torus_multiplication K comult,MonObj.mul_comp]

#print axioms actionKernelLaw_of_group
end Q484.Height
