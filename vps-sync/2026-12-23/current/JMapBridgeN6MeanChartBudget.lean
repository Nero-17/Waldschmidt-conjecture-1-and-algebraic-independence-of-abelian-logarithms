import JMapBridgeN6MeanChartTransfer
import JMapBridgeN6MeanDyadicCost
import JMapBridgeN6ChartRadialMajorant

namespace Q484.PackSeven

/- N6Jet, TeX 842–881. Use both components at hsize and hs of
n6FactoredJetOperator with the actual t, s and f ∘ t. Substitute the mean
section evaluation E, denominator h, approximation constant A and global
bound B from n6MeanActualApproximation. The chart construction must prove
outside and ratio, and the growth estimates must give ha, hb and hL. -/
theorem n6MeanChartBudget {X : Type*} {n : ℕ}
    (E h f : X → ℂ) (M L : ℕ) (η A B : ℝ)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (approx : ∀ y, 4 * η ≤ ‖h y‖ →
      ‖E y / h y ^ M - f y‖ ≤ A * (1/2 : ℝ)^M)
    (globalBound : ∀ y, ‖E y‖ ≤ B)
    (t : (Fin n → ℂ) → X) (s : (Fin n → ℂ) → ℂ)
    (outside : ∀ x, (∀ k, ‖x k‖ = 1) → 4 * η ≤ ‖h (t x)‖)
    (ratio : ∀ x, (∀ k, ‖x k‖ = 1) → s x = E (t x) / h (t x) ^ M)
    (a b : ℕ) (ha : A ≤ (2 : ℝ)^a) (hb : B ≤ (2 : ℝ)^b * (4*η)^M)
    (hL : max a b + 4 ≤ L) :
    (∀ x, (∀ k, ‖x k‖ = 1) → A + 4 * ‖f (t x)‖ ≤ (2 : ℝ)^L) ∧
    (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f (t x)‖ ≤ A * (1/2 : ℝ)^M) := by
  exact n6MeanChartTransfer E h f M L η A B hη hA hB approx globalBound t s outside ratio
    ((n6MeanDyadicCostScaled hη ha hb).trans (pow_le_pow_right₀ (by norm_num) hL))

/- At the same N6Jet call, the local alternative uses the polynomial S
of the section ratio itself. Identify its evaluation on the actual chart,
derive hchart from the coordinate bounds, and discharge hmass from its
coefficients at R^w. Retain the original outside comparison for hs and
supply the scale bounds ha and hL. No global numerator bound is required. -/
theorem n6MeanChartBudgetLocal {σ : Type*} [Fintype σ] {X : Type*} {n : ℕ}
    (E h f : X → ℂ) (M L : ℕ) (η A : ℝ)
    (hA : 0 ≤ A)
    (approx : ∀ y, 4 * η ≤ ‖h y‖ →
      ‖E y / h y ^ M - f y‖ ≤ A * (1/2 : ℝ)^M)
    (t : (Fin n → ℂ) → X) (s : (Fin n → ℂ) → ℂ)
    (outside : ∀ x, (∀ k, ‖x k‖ = 1) → 4 * η ≤ ‖h (t x)‖)
    (ratio : ∀ x, (∀ k, ‖x k‖ = 1) → s x = E (t x) / h (t x) ^ M)
    (chart : (Fin n → ℂ) → σ → ℂ) (S : MvPolynomial σ ℂ)
    (R : ℝ) (w a b : ℕ)
    (heval : ∀ x, (∀ k, ‖x k‖ = 1) → s x = MvPolynomial.eval (chart x) S)
    (hchart : ∀ x, (∀ k, ‖x k‖ = 1) → ∀ l, ‖chart x l‖ ≤ R^w)
    (hmass : n6RadialMass S (R^w) ≤ (2 : ℝ)^b)
    (ha : A ≤ (2 : ℝ)^a) (hL : max a b + 4 ≤ L) :
    (∀ x, (∀ k, ‖x k‖ = 1) → A + 4 * ‖f (t x)‖ ≤ (2 : ℝ)^L) ∧
    (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f (t x)‖ ≤ A * (1/2 : ℝ)^M) := by
  have hs (x) (hx : ∀ k, ‖x k‖ = 1) :
      ‖s x - f (t x)‖ ≤ A * (1/2 : ℝ)^M := by
    rw [ratio x hx]
    exact approx _ (outside x hx)
  refine ⟨?_, hs⟩
  intro x hx
  have small : ‖s x‖ ≤ (2 : ℝ)^(max a b) := by
    rw [heval x hx]
    exact (n6EvalRadialMass S (R^w) (chart x) (hchart x hx)).trans
      (hmass.trans (pow_le_pow_right₀ (by norm_num) (le_max_right _ _)))
  have err : ‖s x - f (t x)‖ ≤ A :=
    (hs x hx).trans (mul_le_of_le_one_right hA
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  have tri := norm_sub_le (s x) (s x - f (t x))
  rw [sub_sub_cancel] at tri
  have cost : A ≤ (2 : ℝ)^(max a b) :=
    ha.trans (pow_le_pow_right₀ (by norm_num) (le_max_left _ _))
  refine le_trans ?_ (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hL)
  rw [pow_add]
  linarith only [tri, err, small, cost, hA]

#print axioms n6MeanChartBudget
#print axioms n6MeanChartBudgetLocal
end Q484.PackSeven
