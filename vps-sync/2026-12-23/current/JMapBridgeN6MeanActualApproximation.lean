import JMapBridgeN6UniformMeanJoin
import Q484.PositiveSection.Approximate

open MeasureTheory Filter Topology Metric Real
open scoped NNReal
namespace Q484.Projection
noncomputable section
set_option maxHeartbeats 3000000

/-- N6Mean, TeX 856–861. At the approximate call, N6Kodaira supplies v and
hs. Local and global chart comparison must supply the weighted integrals
and the unit-frame identifications below. Algebraization supplies s and heval.
The singleton evaluation family keeps this very section in both conclusions. -/
theorem n6MeanActualApproximation {g : ℕ} (κ : ℝ) (hk : 0 < κ)
    (M : ℕ → ℕ) (η : ℕ → ℝ) (hm : ∀ n, 1 ≤ M n) (he : ∀ n, 0 < η n)
    (growth : Tendsto (fun n => (M n : ℝ) * η n) atTop atTop)
    (growM : Tendsto (fun n => (M n : ℝ)) atTop atTop)
    (a r : (Fin g → ℂ) → ℝ) (L T : ℝ≥0)
    (ha : ∀ x, 0 < a x) (hl : LipschitzWith L (fun x => Real.log (a x)))
    (hr : LipschitzWith T r)
    {X S : Type*} (z : X → (Fin g → ℂ)) :
    ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop,
    ∀ (eval : S → X → ℂ) (s : S) (h f cut v : X → ℂ)
      (D V U G A B K : ℝ),
    2 * η n ≤ 1 → 0 ≤ A → 0 ≤ B → 0 ≤ G → 0 ≤ D → 0 < K →
    D ≤ A * (η n)⁻¹ * (2 * η n) ^ M n * G →
    V ≤ (Real.sqrt (K * M n))⁻¹ * D →
    U ≤ B * G →
    (∀ x, 2 * η n ≤ ‖h x‖ → cut x = 1) →
    (∀ x, eval s x = cut x * f x * h x ^ M n - v x) →
    (∀ x, r (z x) = ‖h x‖) →
    (∀ x, 4 * η n ≤ ‖h x‖ → ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (z x) (κ / M n), 2 * η n < r y → DifferentiableAt ℂ F y) ∧
      ‖v x‖ = ‖F (z x)‖ * a (z x) ^ M n ∧
      Real.sqrt (∫ y in closedBall (z x) (κ / M n), a y ^ (2*M n) * ‖F y‖^2) ≤ V) →
    (∀ x, ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (z x) (κ / M n), DifferentiableAt ℂ F y) ∧
      ‖eval s x‖ = ‖F (z x)‖ * a (z x) ^ M n ∧
      Real.sqrt (∫ y in closedBall (z x) (κ / M n), a y ^ (2*M n) * ‖F y‖^2) ≤ U + V) →
    (∀ x, 4 * η n ≤ ‖h x‖ →
      ‖eval s x / h x ^ M n - f x‖ ≤
        (C * (Real.sqrt K)⁻¹ * A * (M n : ℝ)^g * (η n)⁻¹ * G) * (1/2 : ℝ)^M n) ∧
    ∀ x, ‖eval s x‖ ≤ C * (M n : ℝ)^g * ((B + (Real.sqrt K)⁻¹ * A * (η n)⁻¹) * G) := by
  let C := Real.exp (L * κ) * (κ⁻¹)^g * π ^ (-((g : ℝ)/2))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C, hc, ?_⟩
  filter_upwards [n6UniformMeanJoin κ hk M η hm he growth a r L T ha hl hr,
    n6UniformMeanJoinGlobal κ hk M hm growM a L ha hl] with n loc glob
  intro eval s h f cut v D V U G A B K small hA hB hG hD hK hd hs hu hcut heval hz hv hsec
  have coeff : Real.exp (L * κ) * ((M n : ℝ)/κ)^g * π ^ (-((g : ℝ)/2)) =
      C * (M n : ℝ)^g := by
    unfold C
    rw [div_eq_mul_inv, mul_pow]
    ring
  have pos : 0 ≤ C * (M n : ℝ)^g := by positivity
  have point : ∀ x, 4 * η n ≤ ‖h x‖ → ‖v x‖ ≤ C * (M n : ℝ)^g * V := by
    intro x hx
    obtain ⟨F, cont, hol, val, bound⟩ := hv x hx
    obtain ⟨inside, mean⟩ := loc (z x) (by rw [hz]; exact hx)
    have est := mean F cont (fun y hy => hol y hy (inside y hy))
    rw [coeff] at est
    exact val.trans_le (est.trans (mul_le_mul_of_nonneg_left bound pos))
  have sup : ∀ x, ‖eval s x‖ ≤ C * (M n : ℝ)^g * (U + V) := by
    intro x
    obtain ⟨F, cont, hol, val, bound⟩ := hsec x
    have est := glob (z x) F cont hol
    rw [coeff] at est
    exact val.trans_le (est.trans (mul_le_mul_of_nonneg_left bound pos))
  have hM : 1 ≤ (M n : ℝ) := by exact_mod_cast hm n
  obtain ⟨_, result⟩ := Q484.PositiveSection.approximate (fun _ : Unit => eval s)
    h f cut v (M n) g (he n) small hM hA hB hc.le hG hD hK hd hs point hu hcut
    ⟨(), heval, sup⟩
  exact result

#print axioms n6MeanActualApproximation
end
end Q484.Projection
