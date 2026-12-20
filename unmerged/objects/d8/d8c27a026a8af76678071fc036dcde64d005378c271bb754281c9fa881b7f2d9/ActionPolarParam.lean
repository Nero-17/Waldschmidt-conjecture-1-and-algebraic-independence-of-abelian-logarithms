import Q484.HeightFull.VectorOpenNear
import Q484.HeightComplex.MarkedSelfArchCoords
import Q484.HeightFull.MarkedUnitPivotParam
import Q484.HeightFull.ActionParameterIdeal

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

noncomputable def actionPolarDen : Γ((vectorOpen C (e ⁻¹ᵁ U K 1)).left, ⊤) :=
  1 - algebraMap K _ b * (-vectorOpenPivotRatio e 2)^2

noncomputable def actionPolarOpen : C.variety.left.Opens :=
  (e ⁻¹ᵁ U K 1).ι ''ᵁ ((e ⁻¹ᵁ U K 1).toScheme.basicOpen (actionPolarDen e b))

theorem actionPolarLe : actionPolarOpen e b ≤ (e ⁻¹ᵁ U K 1) := by
  rintro _ ⟨x,_,rfl⟩
  exact x.property

noncomputable def actionPolarParam : Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤) :=
  (vectorOpenLE C (actionPolarLe e b)).left.appTop (-vectorOpenPivotRatio e 0)


theorem actionPolarUnit :
    IsUnit ((vectorOpenLE C (actionPolarLe e b)).left.appTop (actionPolarDen e b)) := by
  let V := actionPolarOpen e b
  let O := e ⁻¹ᵁ U K 1
  let f := (vectorOpenLE C (actionPolarLe e b)).left
  apply V.toScheme.toRingedSpace.isUnit_of_isUnit_germ ⊤ (f.appTop (actionPolarDen e b))
  intro x hx
  apply (V.toScheme.mem_basicOpen (f.appTop (actionPolarDen e b)) x hx).mp
  erw [← Scheme.preimage_basicOpen_top f (actionPolarDen e b)]
  change f x ∈ O.toScheme.basicOpen (actionPolarDen e b)
  rw [← O.ι.preimage_image_eq (O.toScheme.basicOpen (actionPolarDen e b))]
  change (f ≫ O.ι) x ∈ V
  have hf : f ≫ O.ι = V.ι := Scheme.homOfLE_ι _ (actionPolarLe e b)
  rw [hf]
  exact x.property

theorem actionPolarIdeal (a : K)
    (cubic : vectorOpenPivotRatio e 2 = (vectorOpenPivotRatio e 0)^3 +
      algebraMap K _ a * vectorOpenPivotRatio e 0 * (vectorOpenPivotRatio e 2)^2 +
      algebraMap K _ b * (vectorOpenPivotRatio e 2)^3) :
    Ideal.span ({(vectorOpenLE C (actionPolarLe e b)).left.appTop (vectorOpenPivotRatio e 0),
      (vectorOpenLE C (actionPolarLe e b)).left.appTop (vectorOpenPivotRatio e 2)} :
      Set Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤)) =
        Ideal.span ({actionPolarParam e b} : Set Γ((vectorOpen C (actionPolarOpen e b)).left, ⊤)) := by
  let f := (vectorOpenLE C (actionPolarLe e b)).left.appTop
  rw [actionPolarParam,map_neg]
  apply actionParameterIdeal _ _ (f (algebraMap K _ a)) (f (algebraMap K _ b))
  · have h := congrArg f cubic
    simp only [map_add,map_mul,map_pow] at h
    exact h
  · have h := actionPolarUnit e b
    rw [actionPolarDen,map_sub,map_one,map_mul,neg_sq,map_pow] at h
    exact h

#print axioms actionPolarUnit
#print axioms actionPolarIdeal

variable {W : WeierstrassCurve.Affine ℂ} [W.IsElliptic]
    (u : C.pointsOver ℂ ≃+ W.Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple W, tripleToAffine W P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

include rep in
theorem actionPolarOrigin (proj : ℂ →+ C.pointsOver ℂ) :
    (0 : C.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b := by
  obtain ⟨h₀,p₀⟩ := markedSelfArchCoords e u rep proj
  rw [← map_zero proj]
  apply (vectorOpenBasicEval C (e ⁻¹ᵁ U K 1) (actionPolarOpen e b) (actionPolarDen e b)
    rfl (proj 0) h₀).mp
  rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
    vectorOpenPivot e _ (proj 0) (vectorOpenPoint_fac C _ (proj 0) h₀) h₀,p₀]
  simp

include rep in
theorem actionPolarEval (y : C.pointsOver ℂ)
    (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b) :
    ev (vectorOpenPoint C _ y hy) (actionPolarParam e b) = markedPivotParam e y := by
  have h₁ := actionPolarLe e b hy
  change ev (vectorOpenPoint C _ y hy ≫ vectorOpenLE C (actionPolarLe e b)) (-vectorOpenPivotRatio e 0) = _
  rw [vectorOpenPoint_le,vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y h₁) h₁, markedPivotParam]
  have hc (k : Fin 3) (hk : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U K k) (j : Fin 3) :
      pivotRatios e k y hk j = affineCoord (y.toMul.left ≫ e) k hk j := chartEval e k y.toMul hk j
  split
  · rename_i h₂
    rw [hc,hc,hc]
    have n := (affineCoord_ne (y.toMul.left ≫ e) 2 h₂ 1).mpr h₁
    apply (eq_div_iff n).mpr
    rw [affineCoord_mul (y.toMul.left ≫ e) 2 1 h₂ h₁ 0]
    ring
  · rename_i h₂
    obtain ⟨P,_,i,hi,coord⟩ := rep y
    have hn : P.val i ≠ 0 := by
      intro h
      apply P.property.1
      funext j
      rw [coord j,h,zero_mul]
      rfl
    have hz : P.val 2 = 0 := by
      rw [coord 2]
      exact mul_eq_zero_of_right _ (not_ne_iff.mp (fun h => h₂ ((affineCoord_ne (y.toMul.left ≫ e) i hi 2).mp h)))
    have hx := X_eq_zero_of_Z_eq_zero P.property.2 hz
    have off : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∉ e ⁻¹ᵁ U K 0 := by
      intro hm
      exact mul_ne_zero hn ((affineCoord_ne (y.toMul.left ≫ e) i hi 0).mpr hm)
        ((coord 0).symm.trans hx)
    rw [hc,neg_eq_zero]
    exact not_ne_iff.mp (fun h => off ((affineCoord_ne (y.toMul.left ≫ e) 1 h₁ 0).mp h))

#print axioms actionPolarOrigin
#print axioms actionPolarEval

include rep in
theorem actionPolarNonzero (h₃ : W.a₃ = 0) (h₆ : W.a₆ = algebraMap K ℂ b)
    (y : C.pointsOver ℂ) (hy : y.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ actionPolarOpen e b)
    (hne : y ≠ 0) :
    ev (vectorOpenPoint C _ y hy) (actionPolarParam e b) ≠ 0 := by
  have h₁ := actionPolarLe e b hy
  obtain ⟨P,hP,i,hi,coord⟩ := rep y
  have hz : P.val 2 ≠ 0 := by
    intro h
    apply hne
    apply u.injective
    rw [map_zero,← hP]
    exact Point.toAffine_of_Z_eq_zero h
  have hc (j : Fin 3) : P.val j = P.val 1 * pivotRatios e 1 y h₁ j := by
    unfold pivotRatios
    rw [chartEval e 1 y.toMul h₁]
    change P.val j = P.val 1 * affineCoord (y.toMul.left ≫ e) 1 h₁ j
    rw [coord 1,mul_assoc,
      ← affineCoord_mul (y.toMul.left ≫ e) i 1 hi h₁ j]
    exact coord j
  have hn := left_ne_zero_of_mul ((hc 2) ▸ hz : P.val 1 * pivotRatios e 1 y h₁ 2 ≠ 0)
  have hd := (vectorOpenBasicEval C (e ⁻¹ᵁ U K 1) (actionPolarOpen e b) (actionPolarDen e b)
    rfl y h₁).mpr hy
  rw [actionPolarDen,map_sub,map_one,map_mul,map_pow,AlgHom.commutes,
    vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y h₁) h₁,neg_sq] at hd
  intro hv
  change ev (vectorOpenPoint C _ y hy ≫ vectorOpenLE C (actionPolarLe e b)) (-vectorOpenPivotRatio e 0) = 0 at hv
  rw [vectorOpenPoint_le,vectorOpenPivot e _ y (vectorOpenPoint_fac C _ y h₁) h₁,neg_eq_zero] at hv
  have hx : P.val 0 = 0 := by rw [hc 0,hv,mul_zero]
  have he := (WeierstrassCurve.Projective.equation_iff _).mp P.property.2
  rw [hx,h₃,h₆] at he
  apply mul_ne_zero (mul_ne_zero (pow_ne_zero 2 hn) hz) hd
  rw [hc 2] at he ⊢
  linear_combination he

#print axioms actionPolarNonzero

end Q484.HeightFull
