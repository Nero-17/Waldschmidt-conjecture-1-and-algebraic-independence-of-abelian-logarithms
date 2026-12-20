import Q484.JointCrystal.ManyPairSymbolicMoving
namespace Q484.JointCrystal
open Q484.HeightGrid Q484.Smooth Q484.Readout Q484.Signed.Direct MvPolynomial
set_option maxHeartbeats 1600000

theorem manyPairQPrice {K V : Type} [Field K] [NumberField K] [Fintype V]
    (q : MvPolynomial V K) (σ : K →ₐ[ℚ] ℂ)
    {R T : ℝ} (P : ℝ) (hr : 50 ≤ R) (ht : 1 ≤ T) (hv : (Fintype.card V:ℝ) ≤ R) :
    let M := ⌈T⌉₊
    let d := ((1+1) * (1+1+2) + 2) * (M+1)
    let bound := Real.exp (((↑(1+1:ℕ):ℝ) * (3 + Real.log 1) + 2) * M) * Real.exp (0 * P) + 2
    q.totalDegree ≤ d → (∀ (ψ : K →+* ℂ) j, ‖ψ (q.coeff j)‖ ≤ bound) →
    (d:ℝ) ≤ T*R^2 ∧ nodeMass σ 1 q ≤ Real.exp (T*R^2) := by
  intro M d bound hd hc
  have hr0 : 0 ≤ R := by linarith
  have ht0 : 0 ≤ T := by linarith
  have hm : (M:ℝ) ≤ 2*T := by
    unfold M
    linarith [Nat.ceil_lt_add_one ht0]
  have hdeg : (d:ℝ) ≤ 30*T := by
    unfold d
    push_cast
    linarith
  have hb : bound ≤ Real.exp (8*M+2) := by
    simp only [bound,Real.log_one,zero_mul,Real.exp_zero,mul_one,add_zero]
    norm_num
    rw [Real.exp_add]
    have h₁ := Real.add_one_le_exp 2
    have h₂ : 1 ≤ Real.exp (8*M) := Real.one_le_exp (by positivity)
    nlinarith
  constructor
  · exact hdeg.trans (by nlinarith [mul_le_mul_of_nonneg_left (show 30 ≤ R^2 by nlinarith) ht0])
  refine (finalJetCoeffMass σ q hd (hc σ.toRingHom)).trans ?_
  have hb0 : 0 ≤ bound := by unfold bound; positivity
  calc
    _ ≤ (Real.exp (d:ℝ))^Fintype.card V * Real.exp (8*M+2) := by
      exact mul_le_mul (pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) _) hb hb0 (by positivity)
    _ ≤ _ := by
      rw [← Real.exp_nat_mul, ← Real.exp_add]
      apply Real.exp_le_exp.mpr
      have h1 := mul_le_mul hv hdeg (Nat.cast_nonneg _) hr0
      have h2 := mul_le_mul_of_nonneg_left hr ht0
      have h3 := mul_le_mul_of_nonneg_left hr (show 0 ≤ T*R by positivity)
      linarith only [h1,h2,h3,ht,hm]

#print axioms manyPairQPrice
end Q484.JointCrystal
