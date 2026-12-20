import Q484.Crystal.ExceptionNeroPeriod

namespace Q484.Crystal
open Q484.General MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

/-- For the common period determinant one root works on the entire direct
sum.  Unused columns of the inverse action are defined by the same rescaling. -/
theorem exceptionNeroPeriodCommon {I κ θ : Type} [Fintype κ]
    (k : ℕ) (T : Matrix κ κ (MvPolynomial θ ℚ))
    (δ : ℂ) (hd : δ ≠ 0) (U : I → M₂) (hu : ∀ i, (U i).det = δ)
    (used : Set κ) (tag : κ → I) (R : κ → M₂)
    (coef : κ → κ → ℂ) (row col : κ → Fin 2)
    (realize : ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∀ s ∈ used, ∀ r,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r s =
        coef r s * (R s * fiveShears (fun j => z (tag s,j)) * (R s)⁻¹) (row r) (col s)) :
    ∃ (a : ℂ) (t : θ → ℂ) (M : Matrix κ κ ℂ),
      a ^ 2 = δ ∧ a ^ k ≠ 0 ∧
      M = a⁻¹ • T.map (eval₂Hom (Rat.castHom ℂ) t) ∧
      (∀ s ∈ used, ∀ r, M r s =
        coef r s * (R s * (U (tag s))⁻¹ * (R s)⁻¹) (row r) (col s)) ∧
      ∀ v : (Fin k → κ) → ℂ,
        (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) t))).mulVec v =
          a ^ k • (tensorMatrix k M).mulVec v := by
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq δ (show 0 < (2 : ℕ) by decide)
  have hn : a ≠ 0 := by
    intro h
    exact hd (by rw [← ha,h]; norm_num)
  have det (i : I) : (a • (U i)⁻¹).det = 1 := by
    rw [Matrix.det_smul, Fintype.card_fin, ha, Matrix.det_nonsing_inv,
      Ring.inverse_eq_inv, hu, mul_inv_cancel₀ hd]
  choose z hz using fun i => fiveShears_surj _ (det i)
  obtain ⟨t,ht⟩ := realize (fun p => z p.1 p.2)
  let B := T.map (eval₂Hom (Rat.castHom ℂ) t)
  refine ⟨a,t,a⁻¹ • B,ha,pow_ne_zero k hn,rfl,?_,?_⟩
  · intro s hs r
    rw [Matrix.smul_apply, smul_eq_mul]
    have h : B r s =
        coef r s * (R s * fiveShears (z (tag s)) * (R s)⁻¹) (row r) (col s) := ht s hs r
    rw [h, hz, Matrix.mul_smul, Matrix.smul_mul, Matrix.smul_apply, smul_eq_mul,
      mul_left_comm (coef r s) a, inv_mul_cancel_left₀ hn]
  · intro v
    rw [← Matrix.smul_mulVec, ← tensorMatrix_smul, smul_inv_smul₀ hn]

/-- An arbitrary extension on unused columns acts identically on a matrix
whose image is supported on the used summands. -/
theorem exceptionNeroPeriodUsed {κ : Type} [Fintype κ] (used : Set κ)
    (M N B : Matrix κ κ ℂ)
    (agree : ∀ j ∈ used, ∀ r, M r j = N r j)
    (supported : ∀ j, j ∉ used → ∀ s, B j s = 0) :
    M * B = N * B := by
  ext r s
  rw [Matrix.mul_apply, Matrix.mul_apply]
  apply Finset.sum_congr rfl
  intro j _
  by_cases hj : j ∈ used
  · rw [agree j hj r]
  · rw [supported j hj s, mul_zero, mul_zero]

#print axioms exceptionNeroPeriodCommon
#print axioms exceptionNeroPeriodUsed
end Q484.Crystal
