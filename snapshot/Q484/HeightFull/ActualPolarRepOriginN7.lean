import Q484.HeightFull.ActualPolarLawGeoOdd

namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem actualPolarRepOriginN7 {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j) :
    ∃ h : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      pivotRatios e 1 (0 : C.pointsOver ℂ) h = ![0,1,0] := by
  obtain ⟨P,hP,i,hi,coord⟩ := rep 0
  rw [map_zero] at hP
  have hz : P.val 2 = 0 := by
    by_contra hn
    change Point.toAffine (markedShort g₂ g₃) P.val = 0 at hP
    rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff _ _).mpr P.property) hn] at hP
    cases hP
  have hx := X_eq_zero_of_Z_eq_zero P.property.2 hz
  have hy := Y_ne_zero_of_Z_eq_zero ((ellipticTriple_iff _ _).mpr P.property) hz
  have h : (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1 := by
    apply (affineCoord_ne ((0 : C.pointsOver ℂ).toMul.left ≫ e) i hi 1).mp
    intro h
    exact hy (by rw [coord 1,h,mul_zero])
  refine ⟨h,?_⟩
  have hc (j : Fin 3) : pivotRatios e 1 (0 : C.pointsOver ℂ) h j = P.val j / P.val 1 := by
    apply (eq_div_iff hy).mpr
    rw [mul_comm]
    unfold pivotRatios
    rw [chartEval e 1 (0 : C.pointsOver ℂ).toMul h]
    change P.val 1 * affineCoord ((0 : C.pointsOver ℂ).toMul.left ≫ e) 1 h j = P.val j
    rw [coord 1,mul_assoc,← affineCoord_mul ((0 : C.pointsOver ℂ).toMul.left ≫ e) i 1 hi h j]
    exact (coord j).symm
  funext j
  rw [hc]
  fin_cases j
  · change P.val 0 / P.val 1 = 0
    rw [hx,zero_div]
  · exact div_self hy
  · change P.val 2 / P.val 1 = 0
    rw [hz,zero_div]

#print axioms actualPolarRepOriginN7
end Q484.HeightFull
