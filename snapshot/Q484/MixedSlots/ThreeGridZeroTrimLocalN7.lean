import Q484.Local.WaveShear

namespace Q484.Crystal.NeroFirstCopy
open Q484.Local IsUltrametricDist

theorem threeGridZeroTrimLocalN7 {I K E : Type} [Fintype I] [DecidableEq I]
    [Field K] [NormedField E] [IsUltrametricDist E]
    (perm : Equiv.Perm I) (ι : K →+* E) (original sample : Matrix I I E)
    {scale H : ℝ} (hs : 0 ≤ scale) (hH : 0 ≤ H)
    (ho : ∀ i j, ‖original i j‖ ≤ (2:ℝ)^H)
    (ht : ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale)) :
    ∀ i j, ‖(sample * (waveShear perm (1 : Matrix I I K)).map ι) i j‖ ≤ (2:ℝ)^H := by
  have hid : (waveShear perm (1 : Matrix I I K)).map ι = 1 := by
    ext i j
    by_cases h : i = j
    · subst j
      simp [waveShear, Matrix.one_apply]
    · have h' := perm.injective.ne h
      simp [waveShear, Matrix.one_apply, h, h']
  rw [hid, Matrix.mul_one]
  intro i j
  have herr : (2:ℝ)^(-40 * scale) ≤ (2:ℝ)^H :=
    Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h := (ht i j).trans herr
  rw [Matrix.sub_apply] at h
  have hb := (norm_add_le_max (original i j) (-(original i j - sample i j))).trans
    (max_le (ho i j) (by rw [norm_neg]; exact h))
  rwa [← sub_eq_add_neg, sub_sub_cancel] at hb

#print axioms threeGridZeroTrimLocalN7
end Q484.Crystal.NeroFirstCopy
