import IntegralFirst

namespace Q484.IntegralFirst
open Finset Filter

theorem eventual_signed_choice {ε l A δ : ℝ} (he : 0 ≤ ε)
    (hl : Real.log (1 + 3 * ε) / Real.log 2 < l) (hd : 0 < δ) :
    ∀ᶠ n : ℕ in atTop, ∀ {Ω : Type} [Fintype Ω] [Nonempty Ω] (error : Ω → ℝ),
      (∑ ω, error ω ^ 2) ≤ (Fintype.card Ω : ℝ) *
        ((2 : ℝ) ^ (A / 2) * ∑ j ∈ (range (n+1)).filter (fun j : ℕ => l * n < (j : ℝ)),
          ε^j * (1+ε)^(n-j) * (n.choose j : ℝ)) ^ 2 →
      ∃ ω, |error ω| < δ := by
  have hlog := (div_lt_iff₀ (Real.log_pos (by norm_num : (1 : ℝ) < 2))).mp hl
  have hbase : (2 : ℝ)^(-l) * (1+3*ε) < 1 := by
    rw [Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2), inv_mul_lt_iff₀ (by positivity),
      mul_one, Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 2)]
    exact (Real.log_lt_iff_lt_exp (by positivity)).mp (by linarith)
  have hlim := (tendsto_pow_atTop_nhds_zero_of_lt_one (by positivity) hbase).const_mul
    ((2 : ℝ) ^ (A / 2))
  rw [mul_zero] at hlim
  filter_upwards [hlim.eventually (gt_mem_nhds hd)] with n hn
  intro Ω inst nonempty error rms
  obtain ⟨ω, hω⟩ := common_signed_choice n ε l ((2 : ℝ) ^ (A / 2)) he
    (by positivity) error rms
  exact ⟨ω, lt_of_le_of_lt hω hn⟩

end Q484.IntegralFirst
