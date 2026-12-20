import Q484.Crystal.ExceptionNeroPeriod
import Q484.MixedSlots.Stopping

namespace Q484.Crystal
open Q484.General Q484.Stopping Q484.MixedSlots MvPolynomial
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

variable {κ θ I L : Type} [Fintype κ] [DecidableEq κ] [Fintype I]

/-- The fixed coefficient allows zero off-diagonal label blocks and arbitrary
fixed changes of coordinates expressed by finite sums of matrix entries. -/
theorem exceptionNeroPeriodStable {k p n D m : ℕ}
    {T : Matrix κ κ (MvPolynomial θ ℚ)} {h : (Fin k → κ) → ℂ}
    {initial F : Set ((Fin k → κ) → ℤ)}
    (stop : SlotStoppedAt k T h p n D m initial F)
    (d : I → ℕ) (U : I → M₂) (hu : ∀ i, (U i).det ≠ 0) (R : L → I → M₂)
    {J : Type} [Fintype J] (coef : κ → κ → J → ℂ) (label : κ → κ → J → L)
    (x y : κ → κ → J → ∀ i, Fin (d i) → Fin 2)
    (realize : ∀ z : I × Fin 5 → ℂ, ∃ t : θ → ℂ, ∀ r s,
      (T.map (eval₂Hom (Rat.castHom ℂ) t)) r s =
        ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
          (R (label r s j) i * fiveShears (fun b => z (i,b)) * (R (label r s j) i)⁻¹)
          (x r s j i) (y r s j i)) :
    ∀ v ∈ equationSpace ℂ F,
      (tensorMatrix k (Matrix.of fun r s =>
        ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
          (R (label r s j) i * (U i)⁻¹ * (R (label r s j) i)⁻¹)
          (x r s j i) (y r s j i))).mulVec v ∈ equationSpace ℂ F := by
  obtain ⟨z,a,ha,he⟩ := exceptionNeroPeriodSlots d U hu R
  obtain ⟨t,ht⟩ := realize z
  have hm : T.map (eval₂Hom (Rat.castHom ℂ) t) =
      a • (Matrix.of fun r s =>
        ∑ j, coef r s j * ∏ i, tensorMatrix (d i)
          (R (label r s j) i * (U i)⁻¹ * (R (label r s j) i)⁻¹)
          (x r s j i) (y r s j i)) := by
    ext r s
    rw [ht, Matrix.smul_apply, Matrix.of_apply, smul_eq_mul, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j _
    rw [he (label r s j) (x r s j) (y r s j), mul_left_comm]
  intro v hv
  have hw := stop.2.2.2.2.2.1 v hv t
  rw [hm, tensorMatrix_smul, Matrix.smul_mulVec] at hw
  have hc := (equationSpace ℂ F).smul_mem (a ^ k)⁻¹ hw
  rwa [inv_smul_smul₀ (pow_ne_zero k ha)] at hc

#print axioms exceptionNeroPeriodStable
end Q484.Crystal
