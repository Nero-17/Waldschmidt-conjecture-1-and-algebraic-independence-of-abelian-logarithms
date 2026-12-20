import Q484.HeightFull.ActualAffineCoordinate
import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualBostPointValue

namespace Q484.HeightFull
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.AddSection
open Q484.Projection.ProjectiveChart Q484.Local Q484.AddChange
open scoped CategoryTheory.MonObj
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000

theorem actualAffineCoordinatePoint {K : Type} [Field K] [Algebra K ℂ]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = A.variety.hom) :
    let O := e ⁻¹ᵁ U K 2
    ∀ z : Γ(pullback (O.ι ≫ A.variety.hom) (fieldSpecMap K ℂ),⊤),
    ∃ P : MvPolynomial (Fin 2) ℂ, ∀ (p : Spec (.of ℂ) ⟶ O.toScheme)
      (hp : p ≫ O.ι ≫ A.variety.hom = fieldSpecMap K ℂ)
      (y : A.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O),
      p ≫ O.ι = y.toMul.left →
      picGeoComplexRing ((actualBostPointLift (A:=A) O p hp).appTop z) =
        MvPolynomial.aeval ![pivotRatios e 2 y hy 0,pivotRatios e 2 y hy 1] P := by
  intro O z
  obtain ⟨P,hP⟩ := actualAffineCoordinate A e he z
  refine ⟨P,?_⟩
  intro p hp y hy py
  let a := actualBostPointLift (A:=A) O p hp
  let π := pullback.fst (O.ι ≫ A.variety.hom) (fieldSpecMap K ℂ)
  have hf : a ≫ π = p := pullback.lift_fst _ _ _
  let x : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen A O := Over.homMk p hp
  have hx : x ≫ vectorOpenMap A O = y.toMul := Over.OverMorphism.ext py
  have coord (j : Fin 3) :
      (Scheme.ΓSpecIso (.of ℂ)).hom (a.appTop (π.appTop (O.topIso.inv (hyperplaneEq e 2 j)))) =
      pivotRatios e 2 y hy j := by
    have eq : π.appTop ≫ a.appTop = p.appTop := by rw [← Scheme.Hom.comp_appTop,hf]
    rw [show a.appTop (π.appTop (O.topIso.inv (hyperplaneEq e 2 j))) =
      p.appTop (O.topIso.inv (hyperplaneEq e 2 j)) from ConcreteCategory.congr_hom eq _]
    have h := actualAffinePivot e x y hx hy j
    rw [map_neg,actualAffineRatioEq,neg_inj] at h
    exact h
  have h := hP a (pullback.lift_snd _ _ _)
  dsimp only at h
  rw [coord 0,coord 1] at h
  exact h
#print axioms actualAffineCoordinatePoint
end Q484.HeightFull

