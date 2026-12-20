import Mathlib
namespace Q484.ChartPhysical
open MvPolynomial
set_option maxHeartbeats 1300000
theorem threeGridSupportN6 {σ F : Type} [Fintype σ] [Field F]
    (q : MvPolynomial σ F) {D : ℕ} (hd : q.totalDegree ≤ D) :
    q.support.card ≤ (D+1)^Fintype.card σ := by
  classical
  have small (i : ↥q.support) (a : σ) : i.val a ≤ D := by
    exact (monomial_le_degreeOf a i.property).trans ((degreeOf_le_totalDegree q a).trans hd)
  let f : ↥q.support → σ → Fin (D+1) := fun i a => ⟨i.val a,Nat.lt_succ_of_le (small i a)⟩
  have hf : Function.Injective f := by
    intro i j h
    apply Subtype.ext
    ext a
    exact congrArg Fin.val (congrFun h a)
  simpa [Fintype.card_fun] using Fintype.card_le_of_injective f hf

theorem threeGridCoeffN6 {σ F : Type} [Fintype σ] [Field F]
    (τ : F →+* ℂ) (q : MvPolynomial σ F) {D H B : ℕ} (hd : q.totalDegree ≤ D)
    (h : ∀ i ∈ q.support, ‖τ (q.coeff i)‖ ≤ (2:ℝ)^H) :
    (∑ j ∈ q.support, ‖τ (q.coeff j)‖) * ((2:ℝ)^B)^q.totalDegree ≤
      (2:ℝ)^(D * Fintype.card σ + H + B * D) := by
  have hc : q.support.card ≤ 2^(D * Fintype.card σ) := by
    rw [pow_mul]
    exact (threeGridSupportN6 q hd).trans
      (Nat.pow_le_pow_left (Nat.lt_two_pow_self (n := D)) _)
  rw [pow_add,pow_add,pow_mul (2:ℝ) B D]
  apply mul_le_mul _ (pow_le_pow_right₀ (one_le_pow₀ (by norm_num)) hd) (by positivity) (by positivity)
  calc
    _ ≤ ∑ _j ∈ q.support, (2:ℝ)^H := Finset.sum_le_sum h
    _ = (q.support.card:ℝ) * 2^H := by simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by exact_mod_cast hc) (by positivity)
#print axioms threeGridCoeffN6
end Q484.ChartPhysical

