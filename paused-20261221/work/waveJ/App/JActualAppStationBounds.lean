import JActualAppStationLength
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem stationSpacing29 (s : ℕ) (U : ℝ) (hs : 0 < s) (hsU : (s:ℝ) ≤ U)
    (hU : 2 ≤ U) (i : ℕ) (hi : i < s) :
    (U^4)⁻¹ ≤ stationAbscissa29 s U (i+1) - stationAbscissa29 s U i := by
  have hu : 0 < U := by linarith
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have base : (U^4)⁻¹ ≤ (U^3)⁻¹ / s := by
    rw [show U^4 = U^3*U by ring, mul_inv, ← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (by positivity) hsr hsU
  refine base.trans ?_
  by_cases iz : i = 0
  · subst i
    simp only [stationAbscissa29, if_true, Nat.zero_add, Nat.one_ne_zero, if_false,
      Nat.cast_one, sub_zero]
    have hu3 : (U^3)⁻¹ ≤ (1:ℝ)/2 := by
      rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 3]
    rw [le_sub_iff_add_le, ← add_div, div_le_iff₀ hsr]
    linarith only [mul_le_mul_of_nonneg_right hu3 hsr.le]
  · simp only [stationAbscissa29, iz, Nat.succ_ne_zero, if_false, Nat.cast_add, Nat.cast_one]
    exact le_of_eq (by ring)

theorem actualStationBounds29 (p : ℕ → ℝ × ℝ) (s : ℕ) (U : ℝ)
    (hs : 0 < s) (hsU : (s:ℝ) ≤ U) (hU : 2 ≤ U)
    (line : ∀ i ≤ s, p i = (stationAbscissa29 s U i, 2*(U^20)⁻¹*stationAbscissa29 s U i))
    (finish : p (s+1) = (1,0)) :
    (∀ i ≤ s+1, |(p i).2| ≤ (U^20)⁻¹) ∧
    (∀ i ∈ Finset.range (s+1), 2*(U^20)⁻¹ ≤ cartesianLength (p i) (p (i+1))) ∧
    ∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1)) =
      1 + 2*((sqrt (1+4*((U^20)⁻¹)^2)-1)/2) := by
  have hu : 0 < U := by linarith
  have m : ∀ i ≤ s, 0 ≤ stationAbscissa29 s U i := by
    intro i
    induction i with
    | zero => simp [stationAbscissa29]
    | succ i ih =>
      intro hi
      linarith only [ih (by omega), stationSpacing29 s U hs hsU hU i hi,
        (show 0 < (U^4)⁻¹ by positivity)]
  refine ⟨?_, ?_, actualStationTotal29 p s U _ hs hU line finish⟩
  · intro i hi
    rcases Nat.eq_or_lt_of_le hi with h | h
    · rw [h, finish]
      simp only [abs_zero]
      positivity
    have hx : stationAbscissa29 s U i ≤ 1/2 := by
      unfold stationAbscissa29
      split
      · norm_num
      · have hsi : (i:ℝ) ≤ s := by exact_mod_cast (show i ≤ s by omega)
        exact sub_le_self _ (div_nonneg (mul_nonneg (sub_nonneg.mpr hsi) (by positivity))
          (by positivity))
    rw [line i (by omega)]
    change |2*(U^20)⁻¹*stationAbscissa29 s U i| ≤ _
    rw [abs_of_nonneg (mul_nonneg (by positivity) (m i (by omega)))]
    linarith only [mul_le_mul_of_nonneg_left hx (show 0 ≤ (U^20)⁻¹ by positivity)]
  · intro i hi
    have h := Finset.mem_range.mp hi
    have small : 2*(U^20)⁻¹ ≤ (U^4)⁻¹ := by
      have h16 : 2 ≤ U^16 :=
        hU.trans (by simpa using pow_le_pow_right₀ (by linarith : 1 ≤ U) (show 1 ≤ (16:ℕ) by decide))
      rw [← div_eq_mul_inv, ← one_div, div_le_div_iff₀ (by positivity) (by positivity)]
      simpa only [one_mul, ← pow_add] using mul_le_mul_of_nonneg_right h16
        (show 0 ≤ U^4 by positivity)
    have diff : (U^4)⁻¹ ≤ (p (i+1)).1 - (p i).1 := by
      by_cases e : i = s
      · subst i
        rw [finish, line s le_rfl]
        simp only [stationAbscissa29, hs.ne', if_false, sub_self, zero_mul, zero_div, sub_zero]
        rw [← one_div, show (1:ℝ)-1/2 = 1/2 by norm_num,
          div_le_div_iff₀ (by positivity) (by norm_num)]
        linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 4]
      · rw [line (i+1) (by omega), line i (by omega)]
        exact stationSpacing29 s U hs hsU hU i (by omega)
    refine small.trans (diff.trans ?_)
    unfold cartesianLength
    refine le_trans ?_ (Real.sqrt_le_sqrt (le_add_of_nonneg_right (sq_nonneg _)))
    rw [Real.sqrt_sq_eq_abs, abs_sub_comm]
    exact le_abs_self _

#print axioms actualStationBounds29
end Q484.Spectral
