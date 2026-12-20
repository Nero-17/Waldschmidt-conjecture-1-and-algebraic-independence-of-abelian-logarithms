import Q484.Smooth.SliceDimension

namespace Q484.HeightGrid
open Q484.Smooth
open scoped Classical
set_option maxHeartbeats 2000000

variable {F : Type} [Field F] [NumberField F] {h m₀ N₂ s₀ u t : ℕ}

theorem singleStationSqrt
    (hwidth : 0 < Fintype.card (sliceData h m₀ N₂ s₀))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2) :
    Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) ×
      (Fin t → sliceEndpoint h m₀ N₂ s₀))) ≤ (2:ℝ)^((t:ℝ)*u) := by
  have hw : (Fintype.card (sliceWords m₀ s₀) : ℝ) = (2:ℝ)^((m₀*s₀ : ℕ):ℝ) := by
    simp only [sliceWords, Fintype.card_fun, Fintype.card_bool, Fintype.card_fin,
      Nat.cast_pow, Nat.cast_ofNat, Real.rpow_natCast]
  have he : (Fintype.card (sliceEndpoint h m₀ N₂ s₀) : ℝ) ≤ (2:ℝ)^((u:ℝ)/2) := by
    unfold sliceEndpoint
    rw [Fintype.card_prod, Nat.cast_mul, hw, mul_comm]
    refine le_trans ?_ (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) size)
    rw [Real.rpow_add (by norm_num : (0:ℝ) < 2),
      Real.rpow_logb (by norm_num : (0:ℝ) < 2) (by norm_num) (by positivity)]
  have hword : (Fintype.card (sliceWords m₀ s₀) : ℝ) ≤ (2:ℝ)^((u:ℝ)/2) := by
    refine le_trans ?_ he
    unfold sliceEndpoint
    rw [Fintype.card_prod]
    exact_mod_cast Nat.le_mul_of_pos_left (Fintype.card (sliceWords m₀ s₀)) hwidth
  have half : (2:ℝ)^((u:ℝ)/2) * (2:ℝ)^((u:ℝ)/2) = (2:ℝ)^(u:ℝ) := by
    rw [← Real.rpow_add (by norm_num : (0:ℝ) < 2), add_halves]
  have left : (Fintype.card (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀) : ℝ) ≤ (2:ℝ)^(u:ℝ) := by
    rw [Fintype.card_prod, Nat.cast_mul]
    exact (mul_le_mul hword he (by positivity) (by positivity)).trans_eq half
  have right := he.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2)
    (half_le_self (Nat.cast_nonneg u : (0:ℝ) ≤ u)))
  refine Real.sqrt_le_iff.mpr ⟨by positivity, ?_⟩
  rw [Fintype.card_prod, Fintype.card_fun, Fintype.card_fun, Fintype.card_fin,
    Nat.cast_mul, Nat.cast_pow, Nat.cast_pow, mul_comm (t:ℝ) (u:ℝ),
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 2), Real.rpow_natCast _ t, sq]
  exact mul_le_mul (pow_le_pow_left₀ (by positivity) left t)
    (pow_le_pow_left₀ (by positivity) right t) (by positivity) (by positivity)

theorem singleStationMassDegree (S : Finset (F →ₐ[ℚ] ℂ))
    (hwidth : 0 < Fintype.card (sliceData h m₀ N₂ s₀))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    {x : ℝ} (degree : (Module.finrank ℚ F : ℝ) ≤ (2:ℝ)^x) :
    (S.card : ℝ) * Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) ×
      (Fin t → sliceEndpoint h m₀ N₂ s₀))) ≤ (2:ℝ)^(x+(t:ℝ)*u) := by
  have hcard := Finset.card_le_univ S
  rw [AlgHom.card] at hcard
  rw [Real.rpow_add (by norm_num : (0:ℝ) < 2)]
  exact mul_le_mul ((Nat.cast_le.mpr hcard).trans degree) (singleStationSqrt hwidth size)
    (by positivity) (by positivity)

theorem singleStationMass (S : Finset (F →ₐ[ℚ] ℂ))
    (hwidth : 0 < Fintype.card (sliceData h m₀ N₂ s₀))
    (size : ((m₀*s₀ : ℕ):ℝ) + Real.logb 2 (Fintype.card (sliceData h m₀ N₂ s₀)) ≤ (u:ℝ)/2)
    {charge : ℝ}
    (fieldCost : Real.logb 2 (Module.finrank ℚ F : ℝ) +
      Real.logb 2 |(NumberField.discr F : ℝ)| / (Module.finrank ℚ F : ℝ) ≤ charge / 3) :
    (S.card : ℝ) * Real.sqrt (Fintype.card ((Fin t → (sliceWords m₀ s₀ × sliceEndpoint h m₀ N₂ s₀)) ×
      (Fin t → sliceEndpoint h m₀ N₂ s₀))) ≤ (2:ℝ)^(charge/3+(t:ℝ)*u) := by
  refine singleStationMassDegree S hwidth size ?_
  have hpos : 0 < (Module.finrank ℚ F : ℝ) := by exact_mod_cast Module.finrank_pos (R := ℚ) (M := F)
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) hpos).mp
  refine (le_add_of_nonneg_right (div_nonneg ?_ hpos.le)).trans fieldCost
  rw [Real.logb]
  exact div_nonneg (Real.log_nonneg (by exact_mod_cast Int.one_le_abs (NumberField.discr_ne_zero F)))
    (Real.log_nonneg (by norm_num))

#print axioms singleStationMass
end Q484.HeightGrid
