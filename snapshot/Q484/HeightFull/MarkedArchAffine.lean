import Q484.HeightFull.MarkedOrbitFiniteBasis
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
open WeierstrassCurve.Affine Q484.Crystal Q484.Height Q484.Height.MarkedUnit
open Q484.HeightGrid Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData
set_option maxHeartbeats 2200000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]
    [Algebra L ℂ] {A : AbelianVariety L} (e : A.variety.left ⟶ space (Fin 3) L)
    (g₂ g₃ : L) (aff : A.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F))
    (inj : Function.Injective aff)
    (compat : ∀ z x y h, aff z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (τ : F →ₐ[L] ℂ)

include compat in
theorem markedArchAffineSome (b : A.pointsOver F) (x y : F) (h) (eq : aff b = .some x y h) :
    let p := restrictPoints A.variety (changeArrow τ) b
    ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 p hy = ![τ x,τ y,1] := by
  intro p
  obtain ⟨hy,hc⟩ := compat b x y h eq
  have hm := (change_mem τ (e ⁻¹ᵁ U L 2) b.toMul).mpr hy
  refine ⟨hm,?_⟩
  funext j
  have he : τ (pivotRatios e 2 b hy j) = pivotRatios e 2 p hm j :=
    change_eval τ _ b.toMul hy hm _
  rw [← he,hc]
  fin_cases j <;> simp

include inj compat in
theorem markedArchAffine (b : A.pointsOver F) (hb : b ≠ 0) :
    let p := restrictPoints A.variety (changeArrow τ) b
    ∃ hy : p.toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
      pivotRatios e 2 p hy = ![τ (markedX (aff b)),τ (markedY (aff b))/2,1] := by
  cases eq : aff b with
  | zero => exact False.elim (((map_ne_zero_iff aff inj).mpr hb) eq)
  | some x y h =>
    rw [show τ (markedY (.some x y h)) / 2 = τ y by
      change τ (2*y) / 2 = τ y
      rw [map_mul,map_ofNat,mul_div_cancel_left₀ _ (by norm_num : (2:ℂ) ≠ 0)]]
    exact markedArchAffineSome e g₂ g₃ aff compat τ b x y h eq

include inj compat in
theorem markedArchAffineXY (proj : ℂ →+ A.pointsOver ℂ) (X Y : ℂ → ℂ)
    (chart : ∀ z, proj z ≠ 0 →
      ∃ hy : (proj z).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ e ⁻¹ᵁ U L 2,
        pivotRatios e 2 (proj z) hy = ![X z,Y z/2,1])
    (b : A.pointsOver F) (z : ℂ) (eq : proj z = restrictPoints A.variety (changeArrow τ) b)
    (hb : b ≠ 0) :
    τ (markedX (aff b)) = X z ∧ τ (markedY (aff b)) = Y z := by
  letI : Algebra F ℂ := τ.toRingHom.toAlgebra
  have ep : Epi (changeArrow τ).left := fieldSpecMap_epi F ℂ
  have hn : proj z ≠ 0 := eq.symm ▸
    (map_ne_zero_iff _ (restrictPoints_injective A.variety (changeArrow τ))).mpr hb
  have hc := chart z hn
  rw [eq] at hc
  obtain ⟨hy,he⟩ := hc
  obtain ⟨_,h⟩ := markedArchAffine e g₂ g₃ aff inj compat τ b hb
  have eq' := h.symm.trans he
  have hx : τ (markedX (aff b)) = X z := congrFun eq' 0
  have hy' : τ (markedY (aff b))/2 = Y z/2 := congrFun eq' 1
  exact ⟨hx,(div_left_inj' (by norm_num : (2:ℂ) ≠ 0)).mp hy'⟩
#print axioms markedArchAffine
#print axioms markedArchAffineXY
end Q484.HeightFull
