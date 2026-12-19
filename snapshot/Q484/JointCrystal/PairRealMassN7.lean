import Q484.JointCrystal.ManyPairQPrice

namespace Q484.JointCrystal
open Q484.HeightGrid MvPolynomial

theorem pairRealMassN7 {L F V ι : Type} [Field L] [NumberField L]
    [Field F] [NumberField F] [Algebra L F] [Fintype V]
    (τ : F →ₐ[ℚ] ℂ) (q : ι → MvPolynomial V L)
    {R T : ℝ} (prec : ℝ) (hr : 50 ≤ R) (ht : 1 ≤ T)
    (hv : (Fintype.card V : ℝ) ≤ R) (H : ℕ) :
    let M := ⌈T⌉₊
    let D := ((1+1) * (1+1+2) + 2) * (M+1)
    let price := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M) *
      Real.exp (0 * prec) + 2
    (∀ u, (q u).totalDegree ≤ D) →
    (∀ u (ψ : L →+* ℂ) j, ‖ψ ((q u).coeff j)‖ ≤ price) →
    T * R^2 * (1 + (⌈R^2⌉₊ : ℝ) * Real.log 2) ≤ H * Real.log 2 →
    (∀ u, (q u).totalDegree ≤ D) ∧
    ∀ u, (∑ j ∈ (q u).support, ‖τ (algebraMap L F ((q u).coeff j))‖) *
      ((2 : ℝ)^⌈R^2⌉₊)^D ≤ (2 : ℝ)^H := by
  intro M D price hd hc budget
  refine ⟨hd, ?_⟩
  intro u
  obtain ⟨hD,hm⟩ := manyPairQPrice (q u) (τ.toRingHom.comp (algebraMap L F)).toRatAlgHom
    prec hr ht hv (hd u) (hc u)
  have hsum : (∑ j ∈ (q u).support, ‖τ (algebraMap L F ((q u).coeff j))‖) ≤
      Real.exp (T * R^2) := by
    simpa [nodeMass] using hm
  refine (mul_le_mul_of_nonneg_right hsum (by positivity : 0 ≤ ((2 : ℝ)^⌈R^2⌉₊)^D)).trans ?_
  have he : (2 : ℝ) = Real.exp (Real.log 2) := (Real.exp_log (by norm_num)).symm
  conv_lhs => rhs; lhs; lhs; rw [he]
  conv_rhs => lhs; rw [he]
  rw [← Real.exp_nat_mul, ← Real.exp_nat_mul, ← Real.exp_add, ← Real.exp_nat_mul]
  apply Real.exp_le_exp.mpr
  have hlog : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have h := mul_le_mul_of_nonneg_right hD
    (show 0 ≤ (⌈R^2⌉₊ : ℝ) * Real.log 2 by positivity)
  linarith only [h,budget]

#print axioms pairRealMassN7
end Q484.JointCrystal
