import Q484.HeightFull.VectorCubicField

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddChange Q484.AddGraph Q484.Main
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2600000

theorem rankMilneAffineOutside {L K : Type} [Field L] [Field K] [Algebra L K] [Algebra K ℂ]
    {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom) (a b : L)
    (image : Set.range e = ↑(vectorCubicSet a b))
    (E : WeierstrassCurve.Affine K) [DecidableEq K]
    (identify : A.pointsOver K ≃+ E.Point)
    (compat : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) :
    (0 : A.pointsOver K).toMul.left (⊥ : PrimeSpectrum K) ∉ e ⁻¹ᵁ U L 2 := by
  letI := NormedField.induced K ℂ (algebraMap K ℂ) (algebraMap K ℂ).injective
  obtain ⟨t,ht,eq⟩ := vectorFieldInfinity (F := K) e a b he image
  have hz : ¬inChart (t.toMul.left ≫ e) 2 := by
    intro hm
    apply (affineCoord_ne (t.toMul.left ≫ e) 1 ht 2).mpr hm
    exact (chartEval e 1 t.toMul ht 2).symm.trans (congrFun eq 2)
  have hzero : t = 0 := by
    apply identify.injective
    rw [map_zero]
    cases h : identify t with
    | zero => rfl
    | some x y hxy => exact (hz (compat t x y hxy h).choose).elim
  subst t
  exact hz

#print axioms rankMilneAffineOutside
end Q484.HeightFull
