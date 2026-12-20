import Q484.HeightFull.ActualOriginCoordinateOdd
import Q484.HeightFull.ActualPolarLawAffine
import Q484.HeightFull.DescendDense
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {g₂ g₃ : ℂ} [(markedShort g₂ g₃).IsElliptic]
    (u : C.pointsOver ℂ ≃+ (markedShort g₂ g₃).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (markedShort g₂ g₃), tripleToAffine (markedShort g₂ g₃) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem actualPolarLawGeoAffine (y : C.pointsOver ℂ) (hne : y ≠ 0) :
    ∃ (h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (x Y : ℂ) (q : (markedShort g₂ g₃).Nonsingular x Y),
      u y = WeierstrassCurve.Affine.Point.some x Y q ∧ pivotRatios e 2 y h = ![x,Y,1] := by
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  have hz : P.val 2 ≠ 0 := by
    intro h
    apply hne
    apply u.injective
    rw [map_zero,← hP]
    exact Point.toAffine_of_Z_eq_zero h
  have h : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2 := by
    apply (affineCoord_ne (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi 2).mp
    intro h
    exact hz (by rw [coord 2,h,mul_zero])
  have hc (j : Fin 3) : pivotRatios e 2 y h j = P.val j / P.val 2 := by
    apply (eq_div_iff hz).mpr
    rw [mul_comm]
    unfold pivotRatios
    rw [chartEval e 2 y.toMul h]
    change P.val 2 * affineCoord (y.toMul.left ≫ e) 2 h j = P.val j
    rw [coord 2,mul_assoc,← affineCoord_mul (y.toMul.left ≫ e) i 2 hi h j]
    exact (coord j).symm
  change Point.toAffine (markedShort g₂ g₃) P.val = u y at hP
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff _ _).mpr P.property) hz] at hP
  refine ⟨h,_,_,_,hP.symm,?_⟩
  funext j
  rw [hc]
  fin_cases j
  · rfl
  · rfl
  · exact div_self hz

include rep in
theorem actualPolarLawGeoOdd (y : C.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1) :
    ∃ hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 1,
      ∀ j : Fin 3, j ≠ 1 → pivotRatios e 1 (-y) hn j = -pivotRatios e 1 y hy j := by
  by_cases hzero : y = 0
  · subst y
    rw [neg_zero]
    obtain ⟨h₁,p₀⟩ := markedSelfArchCoords e u rep (0 : ℂ →+ C.pointsOver ℂ)
    change pivotRatios e 1 (0 : C.pointsOver ℂ) hy = ![0,1,0] at p₀
    refine ⟨hy,?_⟩
    intro j hj
    rw [p₀]
    fin_cases j <;> simp at hj ⊢
  obtain ⟨h,x,Y,q,hq,hc⟩ := actualPolarLawGeoAffine e u rep y hzero
  obtain ⟨h',X,Z,k,hk,hc'⟩ := actualPolarLawGeoAffine e u rep (-y) (neg_ne_zero.mpr hzero)
  rw [map_neg,hq,WeierstrassCurve.Affine.Point.neg_some] at hk
  obtain ⟨ex,ey⟩ := WeierstrassCurve.Affine.Point.some.inj hk
  have ey' : -Y = Z := by simpa [WeierstrassCurve.Affine.negY,markedShort] using ey
  rw [← ex,← ey'] at hc'
  have hn : (-y).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1) := by
    rw [← vectorPlanePivotMem e _ 2 h' 1,hc']
    rw [← vectorPlanePivotMem e _ 2 h 1,hc] at hy
    simpa using hy
  refine ⟨hn,?_⟩
  intro j hj
  have mul (x : C.pointsOver ℂ) (hx : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K 2)
      (hx' : x.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ (e ⁻¹ᵁ U K 1)) :
      pivotRatios e 2 x hx 1 * pivotRatios e 1 x hx' j = pivotRatios e 2 x hx j := by
    unfold pivotRatios
    rw [Q484.AddGraph.chartEval e 2 x.toMul hx,Q484.AddGraph.chartEval e 1 x.toMul hx',Q484.AddGraph.chartEval e 2 x.toMul hx]
    exact (affineCoord_mul (x.toMul.left ≫ e) 2 1 hx hx' j).symm
  apply mul_left_cancel₀ ((vectorPlanePivotMem e _ 2 h' 1).mpr hn)
  rw [mul _ h' hn, mul_neg, hc']
  have hm := mul _ h hy
  rw [hc] at hm
  fin_cases j
  · simpa [neg_div] using hm.symm
  · exact False.elim (hj rfl)
  · simpa [neg_div] using hm.symm

#print axioms actualPolarLawGeoOdd




end Q484.HeightFull

