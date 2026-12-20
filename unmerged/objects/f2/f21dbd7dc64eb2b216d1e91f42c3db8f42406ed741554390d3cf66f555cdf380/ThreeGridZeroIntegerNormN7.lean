import Q484.MixedSlots.ThreeGridZeroLeftNormN7
namespace Q484.MixedSlots
open Q484.Mixed Q484.Smooth Q484.Arch Q484.Local NumberField
open scoped NumberField

theorem threeGridPadicIntegerN7 (p : ℕ) [Fact p.Prime] (n : ℕ) (hn : 0 < n) :
    1 ≤ (n:ℝ) * ‖(n : ℚ_[p])‖ := by
  have hp := (Fact.out : p.Prime)
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases h : p ∣ n
    · obtain ⟨t,rfl⟩ := h
      have ht : 0 < t := by by_contra! hz; simp [Nat.eq_zero_of_le_zero hz] at hn
      have lt : t < p*t := by
        simpa using Nat.mul_lt_mul_of_pos_right hp.one_lt ht
      have hpr : (p : ℝ) ≠ 0 := by exact_mod_cast hp.ne_zero
      rw [Nat.cast_mul,Nat.cast_mul,norm_mul,Padic.norm_p,
        mul_mul_mul_comm,mul_inv_cancel₀ hpr,one_mul]
      exact ih t lt ht
    · rw [Padic.norm_natCast_eq_one_iff.mpr (hp.coprime_iff_not_dvd.mpr h),mul_one]
      exact_mod_cast hn

set_option maxHeartbeats 1800000 in
theorem threeGridZeroIntegerNormN7 {F G V R W : Type} [Field F] [NumberField F]
    [DecidableEq G] {d : ℕ} (J : ℕ)
    (values : R × W → G → (Fin d → ℕ) → F)
    (left : R → W → Matrix (JetIndex d J × G) (JetIndex d J × G) F)
    (hraw : ∀ r w, left r w = productJet J (values (r,w)))
    (p : ℕ) [Fact p.Prime] {E : V → Type} [∀ v, NormedField (E v)]
    [∀ v, IsUltrametricDist (E v)] [∀ v, NormedAlgebra ℚ_[p] (E v)]
    (embed : ∀ v, F →+* E v) (n N deg : ℕ) (hn : 0 < n) (hN : 0 < N)
    (clear : ∀ r w y (k : Fin d → ℕ), (∑ j, k j) ≤ J →
      IsIntegral ℤ (((n*(12*N^4)^deg:ℕ):F) * values (r,w) y k))
    (H : ℝ) (price : Real.log ((n*(12*N^4)^deg:ℕ):ℝ) ≤ H * Real.log 2) :
    ∀ v r w i j, ‖embed v (left r w i j)‖ ≤ (2:ℝ)^H := by
  let D := n*(12*N^4)^deg
  have hd : 0 < D := by unfold D; positivity
  have hpow : (D:ℝ) ≤ (2:ℝ)^H := by
    rw [Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2), ← Real.exp_log (by positivity : (0:ℝ) < D), Real.exp_le_exp, mul_comm (Real.log 2)]
    exact price
  refine threeGridZeroLeftNormN7 J values left hraw embed (fun _ => (D:𝓞 F)) ?_ H ?_
  · intro _ r w y k hk
    rw [map_natCast]
    exact clear r w y k hk
  · intro v
    rw [map_natCast,map_natCast,← map_natCast (algebraMap ℚ_[p] (E v)),norm_algebraMap,norm_one,mul_one]
    exact (threeGridPadicIntegerN7 p D hd).trans (mul_le_mul_of_nonneg_right hpow (norm_nonneg _))

#print axioms threeGridZeroIntegerNormN7
end Q484.MixedSlots
