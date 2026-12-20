import Q484.Criterion.RegisterModel

namespace Q484.Criterion
open Q484.General Q484.Compression Q484.Tensor Q484.Spectral Q484.Smooth Matrix

theorem EntryRange.mono {digits digits' : ℕ} {cap cap' : ℝ} {z : ℂ}
    (hz : EntryRange digits cap z) (hd : digits ≤ digits') (hc : cap ≤ cap') :
    EntryRange digits' cap' z := by
  have hp := pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) hd
  exact ⟨(add_le_add_right (div_le_div_of_nonneg_left (by norm_num : (0:ℝ) ≤ 2)
    (by positivity) hp) ‖z‖).trans (hz.1.trans hc),hz.2.trans hp⟩

variable {H I : Type} [Fintype H] [DecidableEq H] [Fintype I] [DecidableEq I]
    {h m N s copies digits width : ℕ} {cap budget tol : ℝ}
    {sample : Matrix (sliceWords m s × sliceEndpoint h m N s) (sliceEndpoint h m N s) ℂ}

theorem RegisterModel.mono {digits' : ℕ} {cap' budget' tol' : ℝ}
    (reg : RegisterModel H I h m N s copies digits width cap budget tol sample)
    (hd : digits ≤ digits') (hc : cap ≤ cap') (hb : budget ≤ budget') (ht : tol ≤ tol') :
    RegisterModel H I h m N s copies digits' width cap' budget' tol' sample := by
  obtain ⟨blocks,change,right,left,model,h₁,h₂,h₃,h₄,h₅,he,hm⟩ := reg
  exact ⟨blocks,change,right,left,model,fun j b k i l => (h₁ j b k i l).mono hd hc,h₂,
    fun j b i l => (h₃ j b i l).trans hb,fun i l => (h₄ i l).mono hd hc,
    fun i l => (h₅ i l).mono hd hc,fun i l => (he i l).trans ht,hm⟩

theorem RegisterModel.mono_price {M : ℕ}
    (reg : RegisterModel H I h m N s copies (M^11) width ((2:ℝ)^((M:ℝ)^12))
      ((2:ℝ)^((M:ℝ)^12)) tol sample) (price : ℝ) :
    RegisterModel H I h m N s copies (M^14) width ((2:ℝ)^((M:ℝ)^12))
      (max ((2:ℝ)^((M:ℝ)^12)) price) tol sample := by
  apply reg.mono _ le_rfl (le_max_left _ _) le_rfl
  by_cases hM : M = 0
  · simp [hM]
  exact Nat.pow_le_pow_right (by omega) (by decide)

end Q484.Criterion
