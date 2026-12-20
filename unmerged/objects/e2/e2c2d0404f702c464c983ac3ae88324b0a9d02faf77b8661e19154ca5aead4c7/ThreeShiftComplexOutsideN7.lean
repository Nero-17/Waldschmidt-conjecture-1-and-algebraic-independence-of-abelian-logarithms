import Q484.MixedSlots.ThreeShiftCompactPolesN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal Filter
open scoped PeriodPair Topology
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 340000
theorem threeShiftComplexOutsideN7 (L : PeriodPair) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z ∈ K, ∀ ε : ℝ, 0 < ε → ε ≤ 1 →
      (∀ p ∈ L.lattice, ε ≤ ‖z-p‖) →
      ‖tracePeriodZeta L z‖ ≤ C / ε ∧ ‖℘[L] z‖ ≤ C / ε^2 ∧ ‖℘'[L] z‖ ≤ C / ε^3 := by
  obtain ⟨a,ha,za⟩ := threeShiftCompactPole1N7 L K hK
  obtain ⟨b,hb,xb⟩ := threeShiftCompactPole2N7 L K hK
  obtain ⟨c,hc,yc⟩ := threeShiftCompactPole3N7 L K hK
  refine ⟨a+b+c,by positivity,fun z hz ε he h1 h => ?_⟩
  have t := za z hz ε he h1 h
  rw [pow_one] at t
  exact ⟨t.trans (div_le_div_of_nonneg_right (by linarith only [ha,hb,hc]) he.le),
    (xb z hz ε he h1 h).trans (div_le_div_of_nonneg_right (by linarith only [ha,hb,hc]) (by positivity)),
    (yc z hz ε he h1 h).trans (div_le_div_of_nonneg_right (by linarith only [ha,hb,hc]) (by positivity))⟩

#print axioms threeShiftComplexOutsideN7
theorem threeShiftComplexOutside_expN7 {E : Type} [AddCommGroup E] (L : PeriodPair)
    (q : ℂ →+ E) (ker : ∀ z, q z = 0 ↔ z ∈ L.lattice) (K : Set ℂ) (hK : IsCompact K) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (N : ℕ), 0 < N → ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ a y : E, (¬ ∃ u : ℂ, q u = y-a ∧ ‖u‖ ≤ δ/(3*N)) →
      ∀ z ∈ K, q z = y-a →
      ‖tracePeriodZeta L z‖ ≤ C / (δ/(3*N)) ∧
      ‖℘[L] z‖ ≤ C / (δ/(3*N))^2 ∧ ‖℘'[L] z‖ ≤ C / (δ/(3*N))^3 := by
  obtain ⟨C,hC,h⟩ := threeShiftComplexOutsideN7 L K hK
  refine ⟨C,hC,?_⟩
  intro N hn δ hd h1 a y miss z hz he
  have hN : (1 : ℝ) ≤ N := by exact_mod_cast (show 1 ≤ N by omega)
  refine h z hz (δ/(3*N)) (by positivity) ((div_le_iff₀ (by positivity)).mpr (by linarith only [hN,h1])) ?_
  intro p hp
  exact le_of_not_gt fun lt => miss ⟨z-p,by rw [map_sub,he,(ker p).mpr hp,sub_zero],lt.le⟩

#print axioms threeShiftComplexOutside_expN7
end Q484.MixedSlots


