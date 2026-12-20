import Q484.Arch.Support


namespace Q484.Height
open MvPolynomial

noncomputable def familyBits (m M : ℕ) : ℕ :=
  ⌈(M : ℝ) * Real.log (2 * (m : ℝ)) ^ 2⌉₊

theorem family_rounding_budget {m M D d C : ℕ} {W : ℝ}
    (hm : 1 ≤ m) (hM : 1 ≤ M) (hW : 1 ≤ W)
    (hw : W ≤ (2 * (m : ℝ)) ^ C)
    (hd : D ≤ C * M) (hc : (D : ℝ) + 1 ≤ (2 * (m : ℝ)) ^ C)
    (hl : 1 ≤ Real.log (2 * (m : ℝ)))
    (hlarge : (C : ℝ) * (C + (d : ℝ)) + 3 ≤ Real.log 2 * Real.log (2 * (m : ℝ))) :
    2 / (2 : ℝ) ^ familyBits m M * (((D : ℝ) + 1) ^ d * W ^ D) ≤
      1 / (2 : ℝ) ^ (2 * M) := by
  have hm' : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have hM' : (1 : ℝ) ≤ M := by exact_mod_cast hM
  have hd' : (D : ℝ) ≤ C * (M : ℝ) := by exact_mod_cast hd
  have htwo : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have htwo' : Real.log 2 ≤ 1 := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < 2 by norm_num)]
  have hp : 0 < 2 * (m : ℝ) := by positivity
  have hb : (M : ℝ) * Real.log (2 * (m : ℝ)) ^ 2 ≤ familyBits m M :=
    Nat.le_ceil _
  have hcost : Real.log ((D : ℝ) + 1) ≤ (C : ℝ) * Real.log (2 * (m : ℝ)) := by
    simpa only [Real.log_pow] using Real.log_le_log (by positivity) hc
  have hrad : Real.log W ≤ (C : ℝ) * Real.log (2 * (m : ℝ)) := by
    simpa only [Real.log_pow] using Real.log_le_log (by linarith) hw
  have hpos : 0 ≤ (C : ℝ) * Real.log (2 * (m : ℝ)) :=
    mul_nonneg (by positivity) (by linarith)
  have hW' : 0 < W := by linarith
  apply (Real.log_le_log_iff (by positivity) (by positivity)).mp
  rw [Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_div (by norm_num) (by positivity),
      Real.log_one, Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow]
  push_cast
  have h₁ := mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg (α := ℝ) d)
  have h₂ := (mul_le_mul_of_nonneg_left hrad (Nat.cast_nonneg (α := ℝ) D)).trans
    (mul_le_mul_of_nonneg_right hd' hpos)
  have h₃ := mul_le_mul_of_nonneg_right hlarge
    (show 0 ≤ (M : ℝ) * Real.log (2 * (m : ℝ)) from
      mul_nonneg (by positivity) (by linarith))
  have h₄ := mul_le_mul_of_nonneg_right hM'
    (mul_nonneg (Nat.cast_nonneg (α := ℝ) d) hpos)
  have h₅ := mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg (α := ℝ) M)
  have h₆ := mul_le_mul_of_nonneg_left htwo' (Nat.cast_nonneg (α := ℝ) M)
  linarith only [h₁, h₂, h₃, h₄, h₅, h₆, htwo', hM',
    mul_le_mul_of_nonneg_right hb htwo.le]

theorem family_mass {σ : Type*} [Fintype σ] (p : MvPolynomial σ ℂ) (v : σ → ℂ)
    {D : ℕ} {W : ℝ} (hp : p.totalDegree ≤ D) (hW : 1 ≤ W) (hv : ∀ j, ‖v j‖ ≤ W) :
    (∑ e ∈ p.support, ‖e.prod (fun j n => v j ^ n)‖) ≤
      ((D : ℝ) + 1) ^ Fintype.card σ * W ^ D := by
  refine (Q484.Arch.support_monomial_mass p v hW hv).trans ?_
  exact mul_le_mul
    (pow_le_pow_left₀ (by positivity) (add_le_add (Nat.cast_le.mpr hp) le_rfl) _)
    (pow_le_pow_right₀ hW hp) (pow_nonneg (zero_le_one.trans hW) _) (by positivity)

end Q484.Height

