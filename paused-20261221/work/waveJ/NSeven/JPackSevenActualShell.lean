import JPackSevenFrequency
import JPackSevenBudget
namespace Q484.PackSeven

def integerBox (d M : ℕ) : Finset (Fin d → ℤ) :=
  Fintype.piFinset (fun _ : Fin d => Finset.Icc (-(M : ℤ)) (M : ℤ))

def integerShell (d L h : ℕ) : Finset (Fin d → ℤ) :=
  integerBox d (2 ^ (h + 1) * L) \ integerBox d (2 ^ h * L)

theorem mem_box {d M : ℕ} {u : Fin d → ℤ} :
    u ∈ integerBox d M ↔ ∀ i, |u i| ≤ (M : ℤ) := by
  simp only [integerBox, Fintype.mem_piFinset, Finset.mem_Icc, abs_le]

theorem actual_shell_tail {d : ℕ} (c w : (Fin d → ℤ) → ℂ)
    (q H K J W : ℕ) (B : ℝ) (hB : 0 ≤ B)
    (hL : (4 * (⌈4*B⌉₊ : ℝ) + 1)^d ≤ (2 : ℝ)^W)
    (hw : ∀ n, ∀ u ∈ integerShell d ⌈4*B⌉₊ n, ‖w u‖ ≤ (2 : ℝ)^K * ((2 : ℝ)^J)^n)
    (ha : ∀ u : Fin d → ℤ, ∀ i, u i ≠ 0 → ‖c u‖ ≤ (2 : ℝ)^H * min 1 ((B/‖frequency (u i)‖)^q))
    (hbudget : W+K+H+1 ≤ q) (hslope : J+d+1 ≤ q) :
    Summable (fun n => ‖∑ u ∈ integerShell d ⌈4*B⌉₊ n, w u * c u‖) ∧
      ‖∑' n, ∑ u ∈ integerShell d ⌈4*B⌉₊ n, w u * c u‖ ≤ (1/2 : ℝ)^q := by
  have hbox : ∀ n, ∀ u ∈ integerShell d ⌈4*B⌉₊ n, ∀ i,
      -((2^(n+1)*⌈4*B⌉₊ : ℕ) : ℤ) ≤ u i ∧ u i ≤ ((2^(n+1)*⌈4*B⌉₊ : ℕ) : ℤ) := by
    intro n u hu i
    exact abs_le.mp ((mem_box.mp (Finset.mem_sdiff.mp hu).1) i)
  have hdecay : ∀ n, ∀ u ∈ integerShell d ⌈4*B⌉₊ n,
      ‖c u‖ ≤ (2 : ℝ)^H * (1/4 : ℝ)^q * ((1/2 : ℝ)^q)^n := by
    intro n u hu
    have hin := (Finset.mem_sdiff.mp hu).2
    rw [mem_box] at hin
    push_neg at hin
    obtain ⟨j, hj⟩ := hin
    have hr : (2 : ℝ)^n * (⌈4*B⌉₊ : ℝ) < |(u j : ℝ)| := by exact_mod_cast hj
    have hne : u ≠ 0 := by
      intro he
      rw [he, Pi.zero_apply, Int.cast_zero, abs_zero] at hr
      exact (not_lt_of_ge (by positivity)) hr
    obtain ⟨i, hi, hfreq⟩ := frequency_tail u hne q n B hB ⟨j,hr⟩
    rw [mul_assoc]
    exact (ha u i hi).trans (mul_le_mul_of_nonneg_left
      ((min_le_right _ _).trans hfreq) (by positivity))
  obtain ⟨hs,ht⟩ := weighted_shell_tail (integerShell d ⌈4*B⌉₊) (fun _ => c) (fun _ => w)
    q H K J W ⌈4*B⌉₊ hbox hL hw hdecay hbudget hslope
  exact ⟨hs, (norm_tsum_le_tsum_norm hs).trans ht⟩

end Q484.PackSeven

