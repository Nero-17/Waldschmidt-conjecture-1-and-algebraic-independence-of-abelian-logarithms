import Q484.HeightFull.ActualAffineCoordinatePivot
import Q484.HeightFull.ActualBostPointValue
import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem actualUUURead {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    {L : Scheme.{0}} (f : L ⟶ (e ⁻¹ᵁ U K 2).toScheme) (p : Spec (.of ℂ) ⟶ L)
    (y : C.pointsOver ℂ) (fac : p ≫ f ≫ (e ⁻¹ᵁ U K 2).ι = y.toMul.left) :
    ∃ (x Y : ℂ) (h : W.Nonsingular x Y), u y = WeierstrassCurve.Affine.Point.some x Y h ∧
      picGeoComplexRing (p.appTop (f.appTop (actualAffinePivotRatio e 0))) = x ∧
      picGeoComplexRing (p.appTop (f.appTop (actualAffinePivotRatio e 1))) = Y := by
  let O := e ⁻¹ᵁ U K 2
  have hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ O := by
    rw [← fac]
    exact (f (p (⊥ : PrimeSpectrum ℂ))).property
  let r : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C O :=
    Over.homMk (p ≫ f) (by
      change (p ≫ f) ≫ O.ι ≫ C.variety.hom = _
      rw [← Category.assoc,Category.assoc p f O.ι,fac]
      exact Over.w y.toMul)
  have hr : r ≫ vectorOpenMap C O = y.toMul := by
    apply Over.OverMorphism.ext
    exact (Category.assoc p f O.ι).trans fac
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  have hc (j : Fin 3) : P.val j = P.val 2 * pivotRatios e 2 y hy j := by
    unfold pivotRatios
    rw [chartEval e 2 y.toMul hy]
    change P.val j = P.val 2 * affineCoord (y.toMul.left ≫ e) 2 hy j
    rw [coord 2,mul_assoc,← affineCoord_mul (y.toMul.left ≫ e) i 2 hi hy j]
    exact coord j
  have hn : P.val 2 ≠ 0 := by
    intro h
    apply P.property.1
    funext j
    rw [hc j,h,zero_mul]
    rfl
  have eval (j : Fin 3) :
      picGeoComplexRing (p.appTop (f.appTop (actualAffinePivotRatio e j))) = P.val j / P.val 2 := by
    have eq := actualAffinePivot e r y hr hy j
    rw [map_neg,neg_inj] at eq
    change ev r (actualAffinePivotRatio e j) = _
    rw [eq]
    apply (eq_div_iff hn).mpr
    exact (mul_comm _ _).trans (hc j).symm
  change Point.toAffine W P.val = u y at hP
  rw [Point.toAffine_of_Z_ne_zero ((ellipticTriple_iff W _).mpr P.property) hn] at hP
  exact ⟨_,_,_,hP.symm,eval 0,eval 1⟩

#print axioms actualUUURead
end Q484.HeightFull
