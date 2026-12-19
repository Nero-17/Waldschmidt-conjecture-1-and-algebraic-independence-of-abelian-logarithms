import Q484.Arch.Series

namespace Q484.Arch

theorem pairRadialCoeffN7
    (c : ℕ → ℂ) (F : ℂ → ℂ) (n : ℕ)
    {R B : ℝ} (hR : 0 < R)
    (hs : ∀ z : ℂ, ‖z‖ = 1 →
      HasSum (fun j => c j * (R : ℂ)^j * z^j) (F ((R : ℂ)*z)))
    (hb : ∀ z : ℂ, ‖z‖ = 1 → ‖F ((R : ℂ)*z)‖ ≤ B) :
    ‖c n‖ ≤ B / R^n := by
  let e : (Fin 1 → ℕ) ≃ ℕ :=
    { toFun := fun k => k 0
      invFun := fun j _ => j
      left_inv := by
        intro k
        funext i
        fin_cases i
        rfl
      right_inv := fun _ => rfl }
  have hsum (v : Fin 1 → ℂ) (hv : ∀ i, ‖v i‖ = 1) :
      HasSum (fun k : Fin 1 → ℕ =>
        (c (k 0) * (R : ℂ)^(k 0)) * ∏ i, v i ^ k i)
        (F ((R : ℂ)*v 0)) := by
    refine (e.hasSum_iff.mpr (hs (v 0) (hv 0))).congr_fun ?_
    intro k
    simp only [Function.comp_apply, Fin.prod_univ_one]
    <;> rfl
  have h := polycircle_series_coeff_le
    (fun k : Fin 1 → ℕ => c (k 0) * (R : ℂ)^(k 0))
    (fun _ => n) (fun v => F ((R : ℂ)*v 0))
    (by simpa using (hsum (fun _ => 1) (by simp)).summable.norm)
    hsum (B := B) (fun v hv => hb (v 0) (hv 0))
  rw [norm_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hR.le] at h
  exact (le_div_iff₀ (by positivity)).mpr h

#print axioms pairRadialCoeffN7
end Q484.Arch
