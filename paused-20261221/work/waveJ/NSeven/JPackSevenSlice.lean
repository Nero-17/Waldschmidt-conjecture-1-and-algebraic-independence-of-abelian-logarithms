import JPackSevenPeriodic
open MeasureTheory
namespace Q484.PackSeven
noncomputable section

def frequency (n : ℤ) : ℂ := 2 * (Real.pi : ℂ) * Complex.I * (n : ℂ)
def phase (n : ℤ) (t : ℝ) : ℂ := Complex.exp (-frequency n * (t : ℂ))

theorem phase_deriv (n : ℤ) (t : ℝ) :
    HasDerivAt (phase n) (-frequency n * phase n t) t := by
  have hlin : HasDerivAt (fun w : ℂ => -frequency n * w) (-frequency n) (t : ℂ) := by
    simpa using (hasDerivAt_id' (t : ℂ)).const_mul (-frequency n)
  have hc : HasDerivAt (fun w : ℂ => Complex.exp (-frequency n * w))
      (-frequency n * Complex.exp (-frequency n * (t : ℂ))) (t : ℂ) := by
    simpa only [mul_comm] using hlin.cexp
  exact hc.comp_ofReal

theorem phase_end (n : ℤ) : phase n 1 = phase n 0 := by
  have he : -frequency n = ((-n : ℤ) : ℂ) * (2 * (Real.pi : ℂ) * Complex.I) := by
    unfold frequency
    push_cast
    ring
  simp only [phase, Complex.ofReal_one, mul_one, Complex.ofReal_zero, mul_zero,
    Complex.exp_zero, he]
  exact Complex.exp_int_mul_two_pi_mul_I (-n)

theorem phase_unit (n : ℤ) (t : ℝ) : ‖phase n t‖ = 1 := by
  rw [phase, Complex.norm_exp]
  simp [frequency, Complex.mul_re, Complex.mul_im]

theorem slice_decay {Ω : Type*} [MeasurableSpace Ω] (ν : Measure Ω) [IsProbabilityMeasure ν]
    (n : ℤ) (hn : n ≠ 0) (q : ℕ) (A B : ℝ) (F : Ω → ℕ → ℝ → ℂ) (χ : Ω → ℂ)
    (hχ : ∀ ω, ‖χ ω‖ = 1)
    (hF : ∀ ω, ∀ k < q, ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt (F ω k) (F ω (k+1) x) x)
    (hc : ∀ ω, ∀ k ≤ q, ContinuousOn (F ω k) (Set.uIcc (0 : ℝ) 1))
    (hend : ∀ ω, ∀ k < q, F ω k 1 = F ω k 0)
    (htop : ∀ ω, ‖∫ x in (0 : ℝ)..1, F ω q x * phase n x‖ ≤ A * B^q)
    (hzero : ∀ ω, ‖∫ x in (0 : ℝ)..1, F ω 0 x * phase n x‖ ≤ A) :
    ‖∫ ω, (∫ x in (0 : ℝ)..1, F ω 0 x * phase n x) * χ ω ∂ν‖ ≤
      A * min 1 ((B/‖frequency n‖)^q) := by
  have hz : 0 < ‖frequency n‖ := norm_pos_iff.mpr (by
    unfold frequency
    exact mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
      (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hn))
  have hi : Integrable (fun _ω : Ω => A * min 1 ((B/‖frequency n‖)^q)) ν := integrable_const _
  have h := norm_integral_le_of_norm_le (f := fun ω =>
    (∫ x in (0 : ℝ)..1, F ω 0 x * phase n x) * χ ω) hi (Filter.Eventually.of_forall (by
      intro ω
      rw [norm_mul, hχ ω, mul_one]
      exact periodic_decay (F ω) (phase n) (frequency n) q A B (hF ω) (hc ω)
        (fun x _ => phase_deriv n x) (fun k hk => by rw [hend ω k hk, phase_end])
        (htop ω) (hzero ω) hz))
  simpa using h

end
end Q484.PackSeven
