import JVShiftActual
import JXShiftRates
open Filter
namespace Q484.Main

theorem jy_arch_fixed (L : ℕ → ℕ) (J ε : ℝ) (hJ : 0 ≤ J) (he : 0 < ε)
    (hL : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N : ℝ) ^ δ) :
    ∀ᶠ N : ℕ in atTop, (L N : ℝ) * J ≤ (N : ℝ) ^ (ε / 2) := by
  have hd : 0 < ε / 4 := by linarith
  obtain ⟨k, hk⟩ := exists_nat_gt (J ^ (ε / 4)⁻¹)
  filter_upwards [hL _ hd, eventually_ge_atTop k, eventually_ge_atTop 1] with N h hkN hN
  have hn : 0 < (N : ℝ) := by exact_mod_cast (show 0 < N from hN)
  have hjn : J ≤ (N : ℝ) ^ (ε / 4) := by
    have hkn : (k : ℝ) ≤ (N : ℝ) := by exact_mod_cast hkN
    have ht := Real.rpow_le_rpow (Real.rpow_nonneg hJ _) (hk.le.trans hkn) hd.le
    rw [← Real.rpow_mul hJ, inv_mul_cancel₀ hd.ne', Real.rpow_one] at ht
    exact ht
  calc
    _ ≤ (N : ℝ) ^ (ε / 4) * (N : ℝ) ^ (ε / 4) :=
      mul_le_mul h hjn hJ (Real.rpow_nonneg hn.le _)
    _ = _ := by rw [← Real.rpow_add hn, show ε / 4 + ε / 4 = ε / 2 by ring]

theorem jy_power_budget (L : ℕ → ℕ)
    (h : ∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N : ℝ) ^ δ)
    (k : ℕ) (hk : 0 < k) (C : ℕ) :
    ∀ᶠ N : ℕ in atTop, (C : ℝ) * (L N : ℝ)^k < (N : ℝ)^2 := by
  have hk' : (0 : ℝ) < k := by exact_mod_cast hk
  filter_upwards [h (1 / (k : ℝ)) (by positivity), eventually_ge_atTop (C+1)] with N hN hn
  have hb : (L N : ℝ) ^ k ≤ (N : ℝ) := by
    calc
      _ ≤ ((N : ℝ) ^ (1 / (k : ℝ))) ^ k := pow_le_pow_left₀ (by positivity) hN k
      _ = (N : ℝ) ^ ((1 / (k : ℝ)) * (k : ℝ)) := by
        rw [Real.rpow_mul (by positivity : (0 : ℝ) ≤ N), Real.rpow_natCast]
      _ = (N : ℝ) := by rw [div_mul_cancel₀ _ hk'.ne', Real.rpow_one]
  have hc : (C : ℝ) < N := by exact_mod_cast (show C < N from hn)
  rw [pow_two]
  exact (mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg C)).trans_lt
    (mul_lt_mul_of_pos_right hc ((Nat.cast_nonneg C).trans_lt hc))

theorem jy_shift_rates (a b ε : ℝ) (he : 0 < ε) :
    ∃ c : ℕ, ∀ (L : ℕ → ℕ) (g n C H : ℕ) (J : ℝ), 0 ≤ J →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N : ℝ) ^ δ) →
      ∀ᶠ N : ℕ in atTop,
        (3 : ℝ) ≤ N ∧
        6 * ((n+1 : ℕ) : ℝ) * C * (L N : ℝ) ^ (g+1) < (N : ℝ)^2 ∧
        6 * (L N : ℝ)^2 < (N : ℝ)^2 ∧
        (L N : ℝ)*H ≤ (N : ℝ) ∧ (L N : ℝ)*J ≤ (N : ℝ)^(ε/2) ∧
        a+1 < 1*(c:ℝ) ∧ b+1 < ε/2*(c:ℝ) := by
  obtain ⟨c, ha, hb⟩ := shift_exponent_common a b ε he
  refine ⟨c, ?_⟩
  intro L g n C H J hJ hL
  filter_upwards [eventually_ge_atTop 3,
    jy_power_budget L hL (g+1) (by omega) (6*(n+1)*C),
    jy_power_budget L hL 2 (by decide) 6,
    jy_arch_fixed L H 2 (Nat.cast_nonneg H) (by norm_num) hL,
    jy_arch_fixed L J ε hJ he hL] with N hn hi hc hf hj
  refine ⟨by exact_mod_cast hn, ?_, ?_, ?_, hj, ha, hb⟩
  · push_cast at hi ⊢
    exact hi
  · simpa using hc
  · norm_num at hf
    exact hf

theorem jy_shift_total (a b ε : ℝ) (he : 0 < ε) :
    ∃ c : ℕ, ∀ (L : ℕ → ℕ) (g n C H : ℕ) (J : ℝ), 0 ≤ J →
      (∀ δ : ℝ, 0 < δ → ∀ᶠ N : ℕ in atTop, (L N : ℝ) ≤ (N : ℝ) ^ δ) →
      ∀ᶠ N : ℕ in atTop, ∀ (M P G : ℕ), 0 < G →
        M * N ^ 2 ≤ H * G → (P:ℝ) / G ≤ J * (N:ℝ) ^ (-ε) →
        (N:ℝ)^a * ((L N:ℝ)*M/G)^c + (N:ℝ)^b * ((L N:ℝ)*P/G)^c +
        (((n+1 : ℕ) : ℝ) * C * (L N:ℝ)^(g+1) + (L N:ℝ)^2) / (N:ℝ)^2 < 1 := by
  obtain ⟨c, hc⟩ := jy_shift_rates a b ε he
  refine ⟨c, ?_⟩
  intro L g n C H J hJ hL
  filter_upwards [hc L g n C H J hJ hL] with N hn
  obtain ⟨hN, hi, hd, hf, hj, ha, hb⟩ := hn
  intro M P G hg hm hp
  have hn0 : 0 < (N:ℝ) := by linarith
  refine Q484.JXShiftRates.simultaneousBudget M P N H G (L N) J ε a b _ c hN
    (by exact_mod_cast hg) (by positivity) (by positivity) (by positivity)
    (by exact_mod_cast hm) hf hp hj (by simpa using ha) (by linarith only [hb]) ?_
  rw [div_lt_div_iff₀ (by positivity : 0 < (N:ℝ)^2) (by norm_num : (0:ℝ) < 3)]
  linarith only [hi, hd]
end Q484.Main
#print axioms Q484.Main.jy_shift_rates
#print axioms Q484.Main.jy_shift_total
