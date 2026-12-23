import Q484.Unnumbered.RectSubgroup
import Q484.Tensor.Separation
import Q484.Unnumbered20.MinusLog

namespace Q484.Tensor
namespace U25

noncomputable def height (m : ℕ) : ℤ :=
  (2 : ℤ)^⌊(19/20 : ℝ) * (Real.log m / Real.log 2)⌋₊ - 1

noncomputable def scale (m : ℕ) : ℝ :=
  (2 : ℝ) ^ Real.sqrt (Real.log m / Real.log 2)

noncomputable def node (z : ℂ) := sepZ (2 * Real.pi * Complex.I) z

noncomputable def sample (m : ℕ) (z : ℂ) :=
  node z - ((z^2 + (height m : ℂ)*z)/(1 + (height m : ℂ))) • node 1

theorem denominator (m : ℕ) : 1 + (height m : ℂ) ≠ 0 := by
  unfold height
  push_cast
  rw [← add_sub_assoc, add_comm (1 : ℂ), add_sub_cancel_right]
  exact pow_ne_zero _ (by norm_num)

theorem setup {m N : ℕ} (hm : m ∣ N) :
    0 < scale m ∧
    (∀ x, x ∈ rectSubgroup hm (height m) ↔
      ZMod.castHom hm (ZMod m) (x (1,1) - (height m : ZMod N) * x (1,2)) = 0) ∧
    (∀ z : ℂ, (sample m z).transpose = sample m z ∧
      sample m z 1 1 = (height m : ℂ) * sample m z 1 2) ∧
    sample m 1 = 0 := by
  refine ⟨Real.rpow_pos_of_pos (by norm_num) _, rectSubgroup_mem hm (height m),
    fun z => separation_sample_kernel (2 * Real.pi * Complex.I) z (height m : ℂ) (denominator m), ?_⟩
  unfold sample
  rw [one_pow, mul_one, div_self (denominator m), one_smul, sub_self]

theorem branch (n : ℕ) (hn : 0 < n) :
    ∃ b : ℂ, Complex.exp b = (-2 : ℂ)^n ∧ b.im ≠ 0 ∧
      (node b).transpose = node b := by
  obtain ⟨b, he, hb⟩ := Q484.Unnumbered20.minusLog n hn
  refine ⟨b, he, hb, ?_⟩
  ext i j
  simp [node, sepZ, mul_comm]

end U25
end Q484.Tensor
