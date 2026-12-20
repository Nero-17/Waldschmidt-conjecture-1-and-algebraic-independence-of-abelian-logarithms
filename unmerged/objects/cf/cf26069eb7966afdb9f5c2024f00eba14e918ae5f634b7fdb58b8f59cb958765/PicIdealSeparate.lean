import Q484.HeightFull.ActionPolarParam
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192

variable {K : Type} [Field K] [Algebra K ℂ] {C : AbelianVariety K}
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e] (b : K)

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem picIdealSeparate {V : C.variety.left.Opens} (h : V ≤ e ⁻¹ᵁ U K 1)
    (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ V) :
    (ev (vectorOpenPoint C V y hy) ((vectorOpenLE C h).left.appTop (vectorOpenPivotRatio e 0)) = 0 ∧
     ev (vectorOpenPoint C V y hy) ((vectorOpenLE C h).left.appTop (vectorOpenPivotRatio e 2)) = 0) ↔ y = 0 := by
  have aux (j : Fin 3) :
      ev (vectorOpenPoint C V y hy) ((vectorOpenLE C h).left.appTop (vectorOpenPivotRatio e j)) =
        pivotRatios e 1 y (h hy) j := by
    change ev (vectorOpenPoint C V y hy ≫ vectorOpenLE C h) (vectorOpenPivotRatio e j) = _
    rw [vectorOpenPoint_le]
    apply neg_injective
    rw [← map_neg,vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y (h hy)) (h hy)]
  rw [aux,aux]
  constructor
  · rintro ⟨_,hz⟩
    obtain ⟨P,hP,i,hi,hc⟩ := rep y
    have hn : P.val 2 = 0 := by
      rw [hc 2,affineCoord_mul (y.toMul.left ≫ e) i 1 hi (h hy) 2]
      unfold pivotRatios at hz
      rw [chartEval e 1 y.toMul (h hy) 2] at hz
      change affineCoord (y.toMul.left ≫ e) 1 (h hy) 2 = 0 at hz
      rw [hz,mul_zero,mul_zero]
    apply u.injective
    rw [map_zero,← hP]
    exact Point.toAffine_of_Z_eq_zero hn
  · rintro rfl
    obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep (0 : ℂ →+ C.pointsOver ℂ)
    change pivotRatios e 1 (0 : C.pointsOver ℂ) h₀ = ![0,1,0] at p₀
    rw [p₀]
    exact ⟨rfl,rfl⟩
#print axioms picIdealSeparate
end Q484.HeightFull



