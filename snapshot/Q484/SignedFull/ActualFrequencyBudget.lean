import Q484.SignedFull.ActualFrequency
import Q484.Compression.CosetAuxScale
import Q484.Scales.CriterionBudget

namespace Q484.TraceNext
open Q484.Scales Filter
set_option maxRecDepth 8192

theorem actualFrequencyBudget {m D : ℕ → ℕ} (scale : PaperScale m D)
    {k : ℕ} (hk : 0 < k) (dim : ℕ) {z : ℝ} (hz : 0 < z) :
    ∀ᶠ i in atTop, ∀ {n₀ N c d₀ b : ℕ} (v : Fin n₀ → Fin b → ℤ) (η a : ℝ),
      N = (m i)^k → n₀ ≤ dim → c ≤ N^dim →
      (∀ t, v t ≠ 0) →
      (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) →
      2 ≤ auxU k (m i) ∧ 1 + n₀ ≤ (auxU k (m i))^500 ∧
      (∀ t, v t ≠ 0) ∧
      (D i : ℝ)^(η + a*k*(n₀ : ℝ)) * (∏ j, ‖v j‖) ≤ (d₀ : ℝ) ∧
      (Fintype.card (Fin c) : ℝ) ≤ (2 : ℝ) ^ (smoothR (m i) ^ z) := by
  filter_upwards [scale.coset_aux_scale hk dim 0,
    scale.m_top.eventually (grid_size (k := 1) one_pos (k*dim)),
    (scale.U_R 1 1 hz).bound one_pos] with i ha hN hU
  intro n₀ N c d₀ b v η a hmod hw hc hv hvol
  obtain ⟨hA,hd,_⟩ := ha n₀ hw 0 (Nat.zero_le _)
  refine ⟨hA,hd,hv,hvol,?_⟩
  have hu : (auxU 1 (m i):ℝ) ≤ smoothR (m i)^z := by
    simpa only [Real.rpow_one,Real.norm_eq_abs,Nat.abs_cast,
      abs_of_pos (Real.rpow_pos_of_pos (smoothR_pos _) z),one_mul] using hU
  rw [Fintype.card_fin]
  refine (Nat.cast_le.mpr hc).trans (le_trans ?_
    (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hu))
  rw [Real.rpow_natCast,hmod,← pow_mul]
  exact_mod_cast hN

end Q484.TraceNext
