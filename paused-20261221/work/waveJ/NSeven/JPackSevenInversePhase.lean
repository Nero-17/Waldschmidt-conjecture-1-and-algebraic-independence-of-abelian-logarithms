import JPackSevenPhaseCut
namespace Q484.PackSeven
noncomputable section

def inversePhase {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) : ℂ :=
  ∏ j, phase ((-u) j) (x j)

theorem inversePhase_unit {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ) :
    ‖inversePhase u x‖ = 1 := by
  rw [inversePhase, norm_prod]
  simp only [phase_unit, Finset.prod_const_one]

theorem inversePhase_deriv {d : ℕ} (u : Fin d → ℤ) (x : Fin d → ℝ)
    (i : Fin d) (a : ℂ) (t : ℝ) :
    HasDerivAt (fun s => a * inversePhase u (Function.update x i s))
      ((frequency (u i) * a) * inversePhase u (Function.update x i t)) t := by
  simp only [inversePhase, phase_updated]
  have hneg : -frequency ((-u) i) = frequency (u i) := by
    simp [frequency]
  have h := ((phase_deriv ((-u) i) t).mul_const (other_phase (-u) i x)).const_mul a
  rw [hneg] at h
  convert h using 1 <;> ring

theorem frequency_norm (n : ℤ) :
    ‖frequency n‖ = 2 * Real.pi * |(n : ℝ)| := by
  have hn : ‖(n : ℂ)‖ = |(n : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  unfold frequency
  rw [norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, mul_one,
    show ‖(2 : ℂ)‖ = 2 by norm_num, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]

def jetCoeff {d k : ℕ} (c : (Fin d → ℤ) → ℂ) (i : Fin k → Fin d)
    (u : Fin d → ℤ) : ℂ := (∏ a, frequency (u (i a))) * c u

theorem jetCoeff_succ {d k : ℕ} (c : (Fin d → ℤ) → ℂ) (i : Fin (k+1) → Fin d)
    (u : Fin d → ℤ) :
    jetCoeff c i u = frequency (u (i 0)) * jetCoeff c (fun a : Fin k => i a.succ) u := by
  rw [jetCoeff, Fin.prod_univ_succ, jetCoeff, mul_assoc]

end
end Q484.PackSeven
