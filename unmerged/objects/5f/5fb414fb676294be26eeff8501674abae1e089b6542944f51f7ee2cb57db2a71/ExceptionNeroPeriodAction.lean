import Q484.Crystal.ExceptionNeroPeriodGrid

namespace Q484.Crystal
open Q484.General MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem exceptionNeroPeriodAction {I J L κ : Type} [Fintype I] [Fintype J] [Fintype κ]
    (k : ℕ) (T : Matrix κ κ (MvPolynomial (I × Fin 5) ℚ)) (d : I → ℕ)
    (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0)
    (R : L → I → M₂) (coef : κ → κ → J → ℂ) (label : κ → κ → J → L)
    (x y : κ → κ → J → ∀ i, Fin (d i) → Fin 2)
    (grid : ∀ r s, ∀ b : I × Fin 5 → ℕ,
      eval₂Hom (Rat.castHom ℂ) (fun u => (b u : ℂ)) (T r s) =
      ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
        (R (label r s j) i * (neroNatShears b i).val * (R (label r s j) i)⁻¹)
        (x r s j i) (y r s j i)) :
    ∃ (z : I × Fin 5 → ℂ) (a : ℂ), a ≠ 0 ∧ ∀ v : (Fin k → κ) → ℂ,
      (tensorMatrix k (T.map (eval₂Hom (Rat.castHom ℂ) z))).mulVec v =
        a • (tensorMatrix k (Matrix.of fun r s =>
          ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
            (R (label r s j) i * (U i)⁻¹ * (R (label r s j) i)⁻¹)
            (x r s j i) (y r s j i))).mulVec v := by
  obtain ⟨z,a,ha,he⟩ := exceptionNeroPeriodSlots d U hu R
  have hm : T.map (eval₂Hom (Rat.castHom ℂ) z) =
      a • (Matrix.of fun r s =>
        ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
          (R (label r s j) i * (U i)⁻¹ * (R (label r s j) i)⁻¹)
          (x r s j i) (y r s j i)) := by
    ext r s
    rw [Matrix.map_apply, exceptionNeroPeriodGrid (T r s) d R (coef r s) (label r s)
      (x r s) (y r s) (grid r s) z, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he (label r s j) (x r s j) (y r s j), mul_left_comm]
  refine ⟨z,a^k,pow_ne_zero k ha, fun v => ?_⟩
  rw [hm, tensorMatrix_smul, Matrix.smul_mulVec]

#print axioms exceptionNeroPeriodAction
end Q484.Crystal
