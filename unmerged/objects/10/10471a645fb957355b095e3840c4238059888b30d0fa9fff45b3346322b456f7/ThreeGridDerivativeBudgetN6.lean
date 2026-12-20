import Q484.MixedSlots.ThreeGridSpecBoundN6
namespace Q484.ChartPhysical
open Q484.Readout Q484.Smooth Q484.Local Q484.PositiveSection MvPolynomial
set_option maxHeartbeats 2400000
theorem threeGridDerivativeBudgetN6 {Vars ι K F : Type} [Fintype Vars] [Fintype ι]
    [Field K] [Field F] [Algebra K F] {n A d Q B R : ℕ}
    (τ : F →+* ℂ) (x : Vars → ℤ)
    (W : Fin n → ι × Fin 3 → MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (q : MvPolynomial (Vars ⊕ (ι × Fin 3)) K)
    (a : Fin n → ℕ) (ha : a ∈ discIndices n A)
    (hx : ∀ i, ‖(x i : ℂ)‖ ≤ (2:ℝ)^B)
    {L M : ℝ} (hL : 0 ≤ L)
    (hW : ∀ i j, simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) (W i j)) ≤ L)
    (hd : ∀ i j, (W i j).totalDegree ≤ d)
    (hq : simplexMass (MvPolynomial.map (τ.comp (algebraMap K F)) q) ≤ M)
    (hQ : q.totalDegree ≤ Q) :
    let P := nodeDerivativePolynomial (zeroWordD (threeGridField W)) q a
    let p := threeGridManySpecializeN6 F x P
    let D := Q + A*d
    p.totalDegree ≤ D ∧
    (∑ j ∈ p.support, ‖τ (p.coeff j)‖) * ((2:ℝ)^R)^D ≤
      ((D+1:ℕ) : ℝ)^Fintype.card (ι × Fin 3) *
      (((1 + (n:ℝ) * (Fintype.card (Vars ⊕ (ι × Fin 3)) * L * ((Q:ℝ) + d)))^A * M) *
        ((2:ℝ)^B)^D) * ((2:ℝ)^R)^D := by
  classical
  intro P p D
  have hX (i : Fin n) (j : Vars ⊕ (ι × Fin 3)) :
      zeroWordD (threeGridField W) i (X j) = threeGridField W i j := by
    rw [zeroWordD_apply,Finset.sum_eq_single j,pderiv_X_self,mul_one]
    · intro b _ hb
      rw [pderiv_X_of_ne (Ne.symm hb),mul_zero]
    · simp
  have bound := nodeDerivativeBound (A := A) (d := d) (zeroWordD (threeGridField W)) q
    (τ.comp (algebraMap K F)) hL (by
      intro i j
      rw [hX]
      cases j with
      | inl j => simpa [threeGridField,simplexMass] using hL
      | inr j => exact hW i j) (by
      intro i j
      rw [hX]
      cases j with
      | inl j => simp [threeGridField]
      | inr j => exact hd i j) hq hQ a ha
  have hp : p.totalDegree ≤ D := (threeGridSpecDegreeN6 x P).trans bound.1
  have hM := (simplexMass_nonneg _).trans hq
  refine ⟨hp,mul_le_mul_of_nonneg_right ?_ (by positivity)⟩

  refine le_trans (Finset.sum_le_card_nsmul _ _ _ (fun j _ =>
    (threeGridSpecBoundN6 τ x P hx j).trans (mul_le_mul bound.2
      (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) bound.1) (by positivity) (by positivity)))) ?_
  rw [nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (by exact_mod_cast threeGridSupportN6 p hp) (by positivity)
#print axioms threeGridDerivativeBudgetN6
end Q484.ChartPhysical
