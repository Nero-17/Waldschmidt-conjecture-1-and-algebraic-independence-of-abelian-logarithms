import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
namespace Q484.OneEquation
open Real
noncomputable section

def n13Mass (M : ℝ) (j : ℕ) := M ^ (((100:ℝ)⁻¹)^j)
def n13Cut (B δ : ℝ) (s j : ℕ) := B ^ (((δ/4)^s / 200) * (4/δ)^j)

theorem n13_adjacent (M B δ : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hd : 0 < δ)
    (s j : ℕ) :
    n13Mass M j ^ (1/10 : ℝ) = n13Mass M (j+1) ^ 10 ∧
    n13Cut B δ s (j+1) ^ δ = n13Cut B δ s j ^ 4 := by
  constructor
  · unfold n13Mass
    rw [← Real.rpow_mul hM, ← Real.rpow_mul_natCast hM]
    congr 1
    rw [pow_succ]
    push_cast
    ring
  · unfold n13Cut
    rw [← Real.rpow_mul hB, ← Real.rpow_mul_natCast hB]
    congr 1
    rw [pow_succ]
    push_cast
    field_simp
    <;> ring

theorem n13_endpoints (M B δ : ℝ) (hd : 0 < δ) (s : ℕ) :
    n13Mass M 0 = M ∧ n13Cut B δ s s = B ^ (1/200 : ℝ) := by
  refine ⟨by simp [n13Mass], ?_⟩
  unfold n13Cut
  have h : (δ/4)^s * (4/δ)^s = 1 := by
    rw [← mul_pow, show δ/4*(4/δ) = 1 by field_simp, one_pow]
  rw [div_mul_eq_mul_div,h]

theorem n13_step (M B δ C : ℝ) (hM : 0 ≤ M) (hB : 0 ≤ B) (hd : 0 < δ)
    (s : ℕ) (j : Fin s)
    (hc : C ≤ n13Cut B δ s j.val ^ 2)
    (hy : n13Cut B δ s j.val ^ 4 ≤ n13Mass M (j.val+1) ^ 5)
    (hm : 2 ≤ n13Mass M (j.val+1) ^ 5) :
    C * n13Cut B δ s j.val ^ 2 ≤ n13Cut B δ s (j.val+1) ^ δ ∧
    C * n13Cut B δ s j.val ^ 2 - n13Mass M j.val ^ (1/10 : ℝ) ≤
      -(n13Mass M (j.val+1) ^ 5) := by
  obtain ⟨mass,cut⟩ := n13_adjacent M B δ hM hB hd s j.val
  rw [mass,cut]
  have h := mul_le_mul_of_nonneg_right hc (sq_nonneg (n13Cut B δ s j.val))
  rw [← pow_add] at h
  refine ⟨h,?_⟩
  have h2 := mul_le_mul_of_nonneg_right hm (by linarith : 0 ≤ n13Mass M (j.val+1) ^ 5)
  rw [← pow_add] at h2
  exact (sub_le_sub (h.trans hy) h2).trans (by linarith)
end
end Q484.OneEquation
