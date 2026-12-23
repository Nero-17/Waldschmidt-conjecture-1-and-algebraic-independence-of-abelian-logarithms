import Q484Recovery128Cond
import JMapHeightN17Matrix
import Q484.HeightFull.ChosenTransportMatrix

namespace Q484.Native1421
open Q484.HeightGrid Q484.Height Q484.Crystal Matrix MvPolynomial

local notation "τ₀" => (2 * (Real.pi : ℂ) * Complex.I)
theorem period128_ne : τ₀ ≠ 0 :=
  mul_ne_zero (mul_ne_zero (by norm_num) (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero

set_option maxHeartbeats 2400000 in
/-- The chart matrix acts on tangent increments, hence is the inverse
of the label-to-tangent matrix M of the sampling proposition. -/
theorem recovery128_actual {I J F L : Type} [Field F] [Field L] [Algebra F L]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (n : ℕ) (hn : 0 < n)
    (Ω : (F →+* ℂ) → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (detU : ∀ b, (U b).det = τ₀)
    (frame : ∀ b v, U b *ᵥ periodPair v = periodPair ((U b).det • (Ω b).symm v)) :
    let res := fun ρ : L →+* ℂ => ρ.comp (algebraMap F L)
    let K := fun z : MarkParam I J → ℂ =>
      (chosenTransportMatrix row col ℂ).map (eval z)
    let D := fun b => samplePeriodMatrix I J (U b)
    let P := fun b => τ₀ • (D b)⁻¹
    let M := fun z (ρ : L →+* ℂ) =>
      (markedIncrementMatrix row col z n (by exact_mod_cast hn.ne')
        (Ω (res ρ)) (U (res ρ)) ((detU (res ρ)).trans_ne period128_ne))⁻¹
    τ₀ ≠ 0 ∧ (∀ b, D b * P b = τ₀ • (1 : Matrix (Col I J) (Col I J) ℂ)) ∧
    (∀ z ρ, K z * M z ρ = P (res ρ)) ∧
    (∀ z ρ, τ₀ • (M z ρ)⁻¹ = D (res ρ) * K z) ∧
    ∀ z ρ ξ, (τ₀ • (M z ρ)⁻¹) *ᵥ ξ = D (res ρ) *ᵥ (K z *ᵥ ξ) := by
  intro res K D P M
  have hn' : (n : ℂ) ≠ 0 := by exact_mod_cast hn.ne'
  have hu (b) : (U b).det ≠ 0 := (detU b).trans_ne period128_ne
  have hD (b) : IsUnit (D b).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (samplePeriodMatrix_isUnit I J (U b) (hu b))
  have hp (b) : D b * P b = τ₀ • (1 : Matrix (Col I J) (Col I J) ℂ) := by
    unfold P
    rw [Matrix.mul_smul, Matrix.mul_nonsing_inv _ (hD b)]
  have hM (z ρ) : K z * M z ρ = P (res ρ) := by
    let b := res ρ
    let B := markedIncrementMatrix row col z n hn' (Ω b) (U b) (hu b)
    have hB : IsUnit B.det := (Matrix.isUnit_iff_isUnit_det _).mp
      (markedIncrementMatrix_unit row col z n hn' (Ω b) (U b) (hu b))
    have h : (U b).det • B = D b * K z :=
      chosenTransportIncrement row col z n hn' (Ω b) (U b) (hu b) (frame b)
    rw [detU b] at h
    change K z * B⁻¹ = P b
    calc
      _ = (D b)⁻¹ * (D b * (K z * B⁻¹)) :=
        (Matrix.nonsing_inv_mul_cancel_left _ _ (hD b)).symm
      _ = P b := by
        rw [← Matrix.mul_assoc (D b), ← h, Matrix.smul_mul,
          Matrix.mul_nonsing_inv _ hB, Matrix.mul_smul, Matrix.mul_one] <;> rfl
  obtain ⟨ht, inc⟩ := recovery128_complex res M D P K hM hp
  refine ⟨ht,hp,hM,inc,?_⟩
  have hK (z) : IsUnit (K z).det := by
    unfold K
    rw [chosenTransportMatrix_eval, shear_det]
    exact isUnit_one
  have hP (b) : IsUnit (P b).det := by
    apply Matrix.isUnit_det_of_left_inverse (B := τ₀⁻¹ • D b)
    rw [Matrix.smul_mul, hp, smul_smul, inv_mul_cancel₀ ht, one_smul]
  intro z ρ ξ
  have m : (K z)⁻¹ * P (res ρ) = M z ρ := by
    rw [← hM z ρ, Matrix.nonsing_inv_mul_cancel_left _ _ (hK z)]
  have d : τ₀ • (P (res ρ))⁻¹ = D (res ρ) := by
    have t := Matrix.mul_nonsing_inv_cancel_right (P (res ρ)) (D (res ρ)) (hP (res ρ))
    rwa [hp, Matrix.smul_mul, Matrix.one_mul] at t
  have act := (n17_matrix (F := F) (L := L) τ₀ ht P K hK hP z).2 ρ ξ
  change (τ₀ • ((K z)⁻¹ * P (res ρ))⁻¹) *ᵥ ξ =
    (τ₀ • (P (res ρ))⁻¹) *ᵥ (K z *ᵥ ξ) at act
  rwa [m,d] at act

/-- Substitution at the integral nodes in the final jet argument (L2155). -/
theorem recovery128_label_shift {I J F L : Type} [Field F] [Field L] [Algebra F L]
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (row col : J → I) (n : ℕ) (hn : 0 < n)
    (Ω : (F →+* ℂ) → (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ))
    (U : (F →+* ℂ) → Matrix (Fin 2) (Fin 2) ℂ)
    (detU : ∀ b, (U b).det = τ₀)
    (frame : ∀ b v, U b *ᵥ periodPair v = periodPair ((U b).det • (Ω b).symm v)) :
    let res := fun ρ : L →+* ℂ => ρ.comp (algebraMap F L)
    let K := fun z : MarkParam I J → ℂ =>
      (chosenTransportMatrix row col ℂ).map (eval z)
    let D := fun b => samplePeriodMatrix I J (U b)
    let M := fun z (ρ : L →+* ℂ) =>
      (markedIncrementMatrix row col z n (by exact_mod_cast hn.ne')
        (Ω (res ρ)) (U (res ρ)) ((detU (res ρ)).trans_ne period128_ne))⁻¹
    ∀ (a : MarkParam I J → ℤ) (ρ : L →+* ℂ) (θ ξ : Col I J → ℂ),
      let z := fun i => (a i : ℂ)
      τ₀ • (θ + (M z ρ)⁻¹ *ᵥ ξ) = τ₀ • θ + D (res ρ) *ᵥ (K z *ᵥ ξ) := by
  intro res K D M a ρ θ ξ z
  obtain ⟨_,_,_,_,act⟩ := recovery128_actual (L := L) row col n hn Ω U detU frame
  rw [smul_add, ← Matrix.smul_mulVec]
  exact congrArg (fun v => τ₀ • θ + v) (act z ρ ξ)

end Q484.Native1421
