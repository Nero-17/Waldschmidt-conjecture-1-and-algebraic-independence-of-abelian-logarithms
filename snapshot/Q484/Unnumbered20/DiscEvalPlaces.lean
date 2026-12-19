import Q484.PositiveSection.ZeroJointEval

namespace Q484.Unnumbered20
open NumberField MvPolynomial Q484.Local

theorem discEvalArch {F : Type*} [Field F] {n : ℕ} (σ : F →+* ℂ)
    (P : MvPolynomial (Fin n) F) (S M : ℝ) (z : Fin n → ℂ)
    (hd : (P.totalDegree : ℝ) ≤ S)
    (hc : ∀ a, ‖σ (P.coeff a)‖ ≤ Real.exp S)
    (hM : 1 ≤ M) (hz : ∀ i, ‖z i‖ ≤ M) :
    let d := ⌈S⌉₊
    ‖eval z (MvPolynomial.map σ P)‖ ≤
      Real.exp (S + d * Real.log M + n * Real.log ((d : ℝ) + 1)) := by
  classical
  intro d
  have hdeg : P.totalDegree ≤ d := by
    exact_mod_cast hd.trans (Nat.le_ceil S)
  have hcard : (P.support.card : ℝ) ≤ ((d : ℝ) + 1)^n := by
    have h := Q484.Tensor.joint_support_card P hdeg
    rw [Fintype.card_fin] at h
    exact_mod_cast h
  rw [MvPolynomial.eval_eq, support_map_of_injective P σ.injective]
  refine (norm_sum_le _ _).trans ?_
  calc
    _ ≤ ∑ _a ∈ P.support, Real.exp S * M^d := by
      refine Finset.sum_le_sum fun a ha => ?_
      rw [norm_mul, coeff_map, norm_prod]
      refine mul_le_mul (hc a) ?_ (by positivity) (Real.exp_pos _).le
      have ha' : ∑ i ∈ a.support, a i ≤ d := (le_totalDegree ha).trans hdeg
      refine le_trans ?_ (pow_le_pow_right₀ hM ha')
      rw [← Finset.prod_pow_eq_pow_sum]
      refine Finset.prod_le_prod₀ (fun _ _ => norm_nonneg _) fun i _ => ?_
      rw [norm_pow]
      exact pow_le_pow_left₀ (norm_nonneg _) (hz i) _
    _ ≤ ((d : ℝ) + 1)^n * (Real.exp S * M^d) := by
      rw [Finset.sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right hcard (by have := zero_le_one.trans hM; positivity)
    _ = _ := by
      rw [Real.exp_add, Real.exp_add, Real.exp_nat_mul, Real.exp_nat_mul,
        Real.exp_log (lt_of_lt_of_le zero_lt_one hM), Real.exp_log (by positivity)]
      ring

theorem discEvalFinite {F J : Type*} [Field F] [NumberField F] {n : ℕ}
    (P : J → MvPolynomial (Fin n) F) (S : ℝ)
    (hd : ∀ j, ((P j).totalDegree : ℝ) ≤ S)
    (hc : jointEnvelope (K := F) (fun y => ∃ j a, (P j).coeff a = y) S) :
    ∃ (f : FinitePlace F → ℝ) (a : InfinitePlace F → ℝ),
      (∀ v, 0 ≤ f v) ∧ (∀ w, 0 ≤ a w) ∧ (∀ q, coefficientCost q f a ≤ S) ∧
      ∀ (v : FinitePlace F) (x : Fin n → F), (∀ i, v (x i) ≤ 1) →
        ∀ j, v (eval x (P j)) ≤ Real.exp (f v) := by
  obtain ⟨f,a,hf,ha,cost,run⟩ := Q484.PositiveSection.zeroJetEval P ⌈S⌉₊ S
    (fun j => by exact_mod_cast (hd j).trans (Nat.le_ceil S)) hc
  refine ⟨f,a,hf,ha,cost,fun v x hx j => ?_⟩
  simpa only [zero_mul, add_zero] using
    (run x).2.1 v 0 le_rfl (by simpa only [Real.exp_zero] using hx) j

#print axioms discEvalArch
#print axioms discEvalFinite
end Q484.Unnumbered20
