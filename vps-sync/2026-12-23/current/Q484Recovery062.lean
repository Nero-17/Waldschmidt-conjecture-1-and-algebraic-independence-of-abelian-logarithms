import JActualAppRankCharge
import JActualAppStationBounds
namespace Q484.Spectral
open Real Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation
set_option maxHeartbeats 1800000

theorem stationRankPrice062 (s i : ℕ) (U ℓ c h r a main price : ℝ)
    (hs : 0 < s) (hsU : (s:ℝ) ≤ U) (hu : 2 ≤ U) (hi : i ≤ s)
    (hc : 1 ≤ c) (hh : 0 < h) (hr : 0 ≤ r)
    (rank : r ≤ 2*c*h / U^500) (bits : logb 2 c ≤ U) :
    let u := (if i = s then 1 else stationAbscissa29 s U (i+1)) - stationAbscissa29 s U i
    let budget := u*logb 2 c + ℓ*logb 2 h
    let correction := ℓ*logb 2 r + 2*(U^20)⁻¹*logb 2 c
    u ≤ ℓ → ℓ-u ≤ 2*(U^20)⁻¹ → main ≤ budget →
    (r = 0 → price ≤ main) →
    (0 < r → a = 0 → price ≤ max main correction) →
    (0 < r → 0 < a → price ≤ a*logb 2 ((2:ℝ)^(main/a) + (2:ℝ)^(correction/a))) →
    (r = 0 → price-budget ≤ 0) ∧
    (0 < r → correction ≤ budget - 350*ℓ*logb 2 U ∧
      (a = 0 → price-budget ≤ 0) ∧
      (0 < a → price-budget ≤ a*logb 2 (1+(2:ℝ)^(-350*ℓ*logb 2 U/a)))) := by
  intro u budget correction hul hproj hm absent zero positive
  have pos : 0 < U := by linarith
  have spacing : (U^4)⁻¹ ≤ u := by
    dsimp only [u]
    by_cases eq : i = s
    · subst i
      simp only [if_true, stationAbscissa29, (Nat.ne_of_gt hs), if_false, sub_self, zero_mul,
        zero_div, sub_zero]
      rw [← one_div, show (1:ℝ)-1/2 = 1/2 by norm_num,
        div_le_div_iff₀ (by positivity) (by norm_num)]
      linarith [pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2) hu 4]
    · rw [if_neg eq]
      exact stationSpacing29 s U hs hsU hu i (by omega)
  refine ⟨fun hz => sub_nonpos.mpr ((absent hz).trans hm), ?_⟩
  intro hp
  have bound : correction ≤ budget - 350*ℓ*logb 2 U :=
    (actualRankCharge29 U ℓ u c h r hu hc hh hr rank bits
      (spacing.trans hul) hproj).resolve_left (ne_of_gt hp)
  exact ⟨bound, actualStepPrice29 a main correction price budget ℓ U
    (by linarith) (le_trans (by positivity) (spacing.trans hul)) hm bound
    (zero hp) (positive hp)⟩
end Q484.Spectral
