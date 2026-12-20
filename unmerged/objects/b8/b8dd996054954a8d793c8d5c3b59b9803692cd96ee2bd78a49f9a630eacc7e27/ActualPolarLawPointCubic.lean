import Q484.HeightFull.ActualPolarLawChart
import Q484.HeightFull.PicIdealChord
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.AddGraph Q484.Main
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

theorem actualPolarLawPointCubic {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (a b : K)
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet a b))
    {T : Over (Spec (.of K))} [LocallyOfFiniteType T.hom] [IsReduced T.left]
    (f : T ⟶ vectorOpen C (actionPolarOpen e b))
    (A B : Γ(T.left,⊤))
    (coeff : ∀ i : Over.mk (fieldSpecMap K ℂ) ⟶ T,
      ev i A = algebraMap K ℂ a ∧ ev i B = algebraMap K ℂ b) :
    let s := f.left.appTop (actionPolarParam e b)
    let w := f.left.appTop ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2))
    w*(1-A*s*w-B*w^2) = s^3 := by
  intro s w
  apply sub_eq_zero.mp
  apply picIdealComplexExt T
  intro i
  obtain ⟨ha,hb⟩ := coeff i
  let p := i ≫ f ≫ vectorOpenLE C (actionPolarLe e b)
  have hs : ev i s = -ev p (vectorOpenPivotRatio e 0) := map_neg (ev p) _
  have hw : ev i w = -ev p (vectorOpenPivotRatio e 2) := map_neg (ev p) _
  have eq := congrArg (ev p) (actionPolarRingCubic e a b he image)
  simp only [map_add,map_mul,map_pow,AlgHom.commutes] at eq
  simp only [map_sub,map_mul,map_one,map_pow,hs,hw,ha,hb]
  linear_combination -eq
#print axioms actualPolarLawPointCubic
end Q484.HeightFull
