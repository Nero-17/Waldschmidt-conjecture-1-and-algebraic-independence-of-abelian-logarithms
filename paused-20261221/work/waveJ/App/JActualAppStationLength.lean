import JActualAppUniform
import JActualAppStationIndex
import Q484.Spectral.StepLength
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem actualStationLength29 (p : ℕ → ℝ × ℝ) (x : ℕ → ℝ) (s : ℕ) (η : ℝ)
    (start : x 0 = 0) (apex : x s = 1/2)
    (ordered : ∀ i < s, x i ≤ x (i+1))
    (line : ∀ i ≤ s, p i = (x i, 2*η*x i)) (finish : p (s+1) = (1,0)) :
    ∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1)) =
      1 + 2*((sqrt (1+4*η^2)-1)/2) := by
  have segment (i : ℕ) (hi : i ∈ Finset.range s) :
      cartesianLength (p i) (p (i+1)) =
        (x (i+1)-x i)*sqrt (1+4*η^2) := by
    have h := Finset.mem_range.mp hi
    rw [line i h.le, line (i+1) h]
    change sqrt ((x i - x (i+1))^2 + (2*η*x i - 2*η*x (i+1))^2) = _
    rw [show (x i - x (i+1))^2 + (2*η*x i - 2*η*x (i+1))^2 =
      (x (i+1)-x i)^2 * (1+4*η^2) by ring, Real.sqrt_mul (sq_nonneg _),
      Real.sqrt_sq (sub_nonneg.mpr (ordered i h))]
  have last : cartesianLength (p s) (p (s+1)) = (1/2)*sqrt (1+4*η^2) := by
    rw [line s le_rfl, apex, finish]
    change sqrt (((1:ℝ)/2-1)^2 + (2*η*(1/2)-0)^2) = _
    rw [show ((1:ℝ)/2-1)^2 + (2*η*(1/2)-0)^2 = (1/2:ℝ)^2*(1+4*η^2) by ring,
      Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by norm_num : (0:ℝ) ≤ 1/2)]
  rw [Finset.sum_range_succ, last, Finset.sum_congr rfl segment, ← Finset.sum_mul,
    Finset.sum_range_sub x, apex, start]
  ring

noncomputable def stationAbscissa29 (s : ℕ) (U : ℝ) (i : ℕ) : ℝ :=
  if i = 0 then 0 else 1/2 - ((s : ℝ)-i) * (U^3)⁻¹ / s

theorem actualStationTotal29 (p : ℕ → ℝ × ℝ) (s : ℕ) (U η : ℝ)
    (hs : 0 < s) (hU : 2 ≤ U)
    (line : ∀ i ≤ s, p i = (stationAbscissa29 s U i, 2*η*stationAbscissa29 s U i))
    (finish : p (s+1) = (1,0)) :
    ∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1)) =
      1 + 2*((sqrt (1+4*η^2)-1)/2) := by
  refine actualStationLength29 p (stationAbscissa29 s U) s η
    (by simp [stationAbscissa29]) (by simp [stationAbscissa29, hs.ne']) ?_ line finish
  intro i hi
  have hu : 0 < U := by linarith
  have hsr : 0 < (s : ℝ) := by exact_mod_cast hs
  have hsmall : (U^3)⁻¹ ≤ (1:ℝ)/2 := by
    rw [← one_div, div_le_div_iff₀ (by positivity) (by norm_num)]
    have hpow := pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hU 3
    linarith
  by_cases iz : i = 0
  · subst i
    simp only [stationAbscissa29, if_true, Nat.zero_add, Nat.one_ne_zero, if_false,
      Nat.cast_one]
    apply sub_nonneg.mpr
    apply (div_le_iff₀ hsr).mpr
    nlinarith [mul_le_mul_of_nonneg_left hsmall hsr.le,
      (show 0 ≤ (U^3)⁻¹ by positivity)]
  · simp only [stationAbscissa29, iz, Nat.succ_ne_zero, if_false, Nat.cast_add,
      Nat.cast_one]
    exact sub_le_sub_left (div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right (by linarith) (by positivity)) hsr.le) _

#print axioms actualStationLength29
#print axioms actualStationTotal29

theorem stationIndexLength29 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsu : (s : ℝ) ≤ U) (i : ℕ) (hi : i < s+1) :
    cartesianLength (chainPosition s U (stationIndex29 s i))
      (chainPosition s U (stationIndex29 s (i+1))) =
      stationLength (stationAbscissa s U) (U^20)⁻¹ s i := by
  have hzero := (stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsu).1
  have hpoint (k : ℕ) (hk : k ≤ s) :
      chainPosition s U (stationIndex29 s k) =
        stationPoint (U^20)⁻¹ (stationAbscissa s U k) := by
    cases k with
    | zero => simp [stationIndex29, chainPosition, stationPoint, hzero]
    | succ k =>
      rw [stationIndex29, dif_pos (show k < s by omega)]
      rfl
  rw [hpoint i (by omega)]
  by_cases he : i = s
  · subst i
    have hlast : chainPosition s U (stationIndex29 s (s+1)) = (1,0) := by
      simp [stationIndex29, chainPosition]
    rw [hlast, stationLength, if_pos rfl]
    unfold cartesianLength stationPoint
    simp only
    congr 1
    ring
  · rw [hpoint (i+1) (by omega), stationLength, if_neg he]
    unfold cartesianLength stationPoint
    simp only
    congr 1
    ring

#print axioms stationIndexLength29
end Q484.Spectral
