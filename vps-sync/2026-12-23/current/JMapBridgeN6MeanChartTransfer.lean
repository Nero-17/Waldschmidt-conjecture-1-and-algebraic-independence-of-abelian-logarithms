import JMapBridgeN6MeanActualApproximation
import JMapBridgeN6FactoredJetOperator

namespace Q484.PackSeven

/- N6Jet 在 n6FactoredJetOperator 的 hsize、hs 调用位依序使用两项结论。
   将 Q484.Projection.n6MeanActualApproximation 返回的同一 eval s 代入 E，
   两项实际系数代入 A、B。实际图表仍须给出外管条件、截面比值恒等式和预算。 -/
theorem n6MeanChartTransfer {X : Type*} {n : ℕ}
    (E h f : X → ℂ) (M L : ℕ) (η A B : ℝ)
    (hη : 0 < η) (hA : 0 ≤ A) (hB : 0 ≤ B)
    (approx : ∀ y, 4 * η ≤ ‖h y‖ →
      ‖E y / h y ^ M - f y‖ ≤ A * (1/2 : ℝ)^M)
    (globalBound : ∀ y, ‖E y‖ ≤ B)
    (t : (Fin n → ℂ) → X) (s : (Fin n → ℂ) → ℂ)
    (outside : ∀ x, (∀ k, ‖x k‖ = 1) → 4 * η ≤ ‖h (t x)‖)
    (ratio : ∀ x, (∀ k, ‖x k‖ = 1) → s x = E (t x) / h (t x) ^ M)
    (budget : 5 * A + 4 * B / (4 * η)^M ≤ (2 : ℝ)^L) :
    (∀ x, (∀ k, ‖x k‖ = 1) → A + 4 * ‖f (t x)‖ ≤ (2 : ℝ)^L) ∧
    (∀ x, (∀ k, ‖x k‖ = 1) → ‖s x - f (t x)‖ ≤ A * (1/2 : ℝ)^M) := by
  have hs (x) (hx : ∀ k, ‖x k‖ = 1) :
      ‖s x - f (t x)‖ ≤ A * (1/2 : ℝ)^M := by
    rw [ratio x hx]
    exact approx _ (outside x hx)
  refine ⟨?_, hs⟩
  intro x hx
  have pos : 0 < 4 * η := by positivity
  have small : ‖s x‖ ≤ B / (4 * η)^M := by
    rw [ratio x hx, norm_div, norm_pow]
    exact div_le_div₀ hB (globalBound _) (pow_pos pos M)
      (pow_le_pow_left₀ pos.le (outside x hx) M)
  have err : ‖s x - f (t x)‖ ≤ A :=
    (hs x hx).trans (mul_le_of_le_one_right hA
      (pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)))
  have tri := norm_sub_le (s x) (s x - f (t x))
  rw [sub_sub_cancel] at tri
  apply le_trans _ budget
  rw [mul_div_assoc]
  linarith only [tri, small, err]

#print axioms n6MeanChartTransfer
end Q484.PackSeven
