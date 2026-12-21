import JSGeoSigned
namespace Q484.Refs25
open scoped Classical
theorem selectedDiscLower {ι : Type} [Fintype ι] (S : Finset ι)
    (μ : ι → ℝ) (P q D a : ℝ) (hP : 0 ≤ P) (hq : 0 ≤ q)
    (hμ : ∀ w, 0 ≤ μ w) (hn : ∑ w, μ w = 1)
    (hm : D ^ (-a) ≤ ∑ w ∈ S, μ w) :
    (D ^ (-a) * P / 3 - q) * Real.log 2 ≤
      ∑ w, μ w * Real.log ((2 : ℝ) ^ (if w ∈ S then P / 3 else -q)) := by
  have he : (∑ w, μ w * Real.log ((2 : ℝ) ^ (if w ∈ S then P / 3 else -q))) =
      ∑ w, ((if w ∈ S then μ w else 0) * ((P / 3 + q) * Real.log 2) -
        μ w * (q * Real.log 2)) := by
    apply Finset.sum_congr rfl
    intro w _
    rw [Real.log_rpow (by norm_num : (0 : ℝ) < 2)]
    by_cases hw : w ∈ S <;> simp [hw] <;> ring
  have hf : Finset.univ.filter (fun w => w ∈ S) = S := by ext; simp
  rw [he, Finset.sum_sub_distrib, ← Finset.sum_mul, ← Finset.sum_mul,
    ← Finset.sum_filter, hf, hn]
  have hm0 : 0 ≤ ∑ w ∈ S, μ w := Finset.sum_nonneg (fun w _ => hμ w)
  have h := mul_le_mul_of_nonneg_right hm hP
  have hl := Real.log_pos (by norm_num : (1 : ℝ) < 2)
  linarith [mul_le_mul_of_nonneg_right h hl.le,
    mul_nonneg (mul_nonneg hm0 hq) hl.le]
end Q484.Refs25
