import JPackSevenSlice
import JPackSevenCutoff
namespace Q484.PackSeven

theorem max_frequency {d : ℕ} (u : Fin d → ℤ) (hu : u ≠ 0) :
    ∃ i : Fin d, u i ≠ 0 ∧ ∀ j : Fin d, |(u j : ℝ)| ≤ ‖frequency (u i)‖ := by
  obtain ⟨k, hk⟩ : ∃ k, u k ≠ 0 := by
    by_contra! h
    exact hu (funext h)
  have hs : (Finset.univ : Finset (Fin d)).Nonempty := ⟨k, Finset.mem_univ k⟩
  obtain ⟨i, _, hi⟩ := Finset.exists_max_image Finset.univ (fun j => |(u j : ℝ)|) hs
  have hmax (j : Fin d) : |(u j : ℝ)| ≤ |(u i : ℝ)| := hi j (Finset.mem_univ j)
  have hne : u i ≠ 0 := by
    intro he
    have hp : 0 < |(u k : ℝ)| := abs_pos.mpr (by exact_mod_cast hk)
    have hh := hmax k
    rw [he, Int.cast_zero, abs_zero] at hh
    exact (not_lt_of_ge hh) hp
  refine ⟨i, hne, fun j => (hmax j).trans ?_⟩
  have hn : ‖(u i : ℂ)‖ = |(u i : ℝ)| := by
    rw [← Complex.ofReal_intCast, Complex.norm_real, Real.norm_eq_abs]
  have ht : ‖(2 : ℂ)‖ = 2 := by norm_num
  unfold frequency
  rw [norm_mul, norm_mul, norm_mul, hn, Complex.norm_I, mul_one,
    ht, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos]
  exact le_mul_of_one_le_left (abs_nonneg _) (by linarith [Real.pi_gt_three])

theorem frequency_tail {d : ℕ} (u : Fin d → ℤ) (hu : u ≠ 0)
    (q h : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hs : ∃ j, (2 : ℝ)^h * (⌈4*B⌉₊ : ℝ) < |(u j : ℝ)|) :
    ∃ i, u i ≠ 0 ∧ (B/‖frequency (u i)‖)^q ≤
      (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^h := by
  obtain ⟨i, hi, hb⟩ := max_frequency u hu
  obtain ⟨j, hj⟩ := hs
  exact ⟨i, hi, cutoff_decay q h hB (hj.trans_le (hb j))⟩

end Q484.PackSeven
