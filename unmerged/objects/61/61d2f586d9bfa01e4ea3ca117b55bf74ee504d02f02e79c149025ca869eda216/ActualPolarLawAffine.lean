import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actualPolarLawAffine {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) :
    let p := vectorOpenPoint C _ y hy
    let w := (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 2)
    ev p w ≠ 0 →
    ∃ (x Y : ℂ) (h : W.Nonsingular x Y), u y = WeierstrassCurve.Affine.Point.some x Y h ∧
      Y ≠ 0 ∧ ev p (actionPolarParam e b) = -x/Y ∧ ev p w = -1/Y := by
  intro p w
  have h₁ := actionPolarLe e b hy
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  have hc (j : Fin 3) : P.val j = P.val 1 * pivotRatios e 1 y h₁ j := by
    unfold pivotRatios
    rw [chartEval e 1 y.toMul h₁]
    change P.val j = P.val 1 * affineCoord (y.toMul.left ≫ e) 1 h₁ j
    rw [coord 1,mul_assoc,← affineCoord_mul (y.toMul.left ≫ e) i 1 hi h₁ j]
    exact coord j
  have hn : P.val 1 ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [hc j,h,zero_mul]
    rfl
  have eval (j : Fin 3) :
      ev p ((vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e j)) =
      -pivotRatios e 1 y h₁ j := by
    change ev (vectorOpenPoint C _ y hy ≫ vectorOpenLE C (actionPolarLe e b)) (-vectorOpenPivotRatio e j) = _
    rw [vectorOpenPoint_le,vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y h₁) h₁]
  intro hw
  have hz : P.val 2 ≠ 0 := by
    rw [hc 2]
    apply mul_ne_zero hn
    intro h
    exact hw ((eval 2).trans (neg_eq_zero.mpr h))
  change Point.toAffine W P.val = u y at hP
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hz] at hP
  refine ⟨_,_,_,hP.symm,div_ne_zero hn hz,?_,?_⟩
  · rw [actionPolarParam,eval 0]
    field_simp
    linear_combination hc 0
  · unfold w
    rw [eval 2]
    field_simp
    linear_combination hc 2

#print axioms actualPolarLawAffine
end Q484.HeightFull

