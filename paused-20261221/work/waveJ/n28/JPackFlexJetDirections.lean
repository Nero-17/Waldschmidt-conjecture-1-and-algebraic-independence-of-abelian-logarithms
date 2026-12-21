import JPackFlexDirections
import Q484.CrystalFull.JetShiftPolynomial
namespace Q484.N28
open Q484.CrystalFull
variable {K : Type} [NormedField K] [CharZero K]

theorem flex_normalize_jetShiftLine (a w : Fin 5 → K) (hp : ‖(2 : K)‖ < 1) :
    ∃ n : ℕ, ∃ v : Fin 5 → K, (∀ i, ‖v i‖ ≤ 1) ∧
      (∀ i, jetShiftLine a v i = PowerSeries.C (a i) +
        PowerSeries.C (w i) * (PowerSeries.C ((2 : K)^n) * PowerSeries.X)) ∧
      0 < ‖(2 : K)^n‖ ∧
      ∀ δ : K, ‖δ‖ < ‖(2 : K)^n‖ →
        ‖δ/(2 : K)^n‖ < 1 ∧ a + δ • w = a + (δ/(2 : K)^n) • v := by
  obtain ⟨n,v,hv,hbound,hpos,hend⟩ := flex_normalize_directions a w hp
  refine ⟨n,v,hbound,?_,hpos,hend⟩
  intro i
  unfold jetShiftLine
  rw [hv i,map_mul]
  ring

theorem flex_jet_direction_disk (r u : K) (hp : ‖(2 : K)‖ < 1) :
    let C := flexDirection r u
    let w : Fin 5 → K := ![C.a₁,C.a₂,C.a₃,C.a₄,C.a₆]
    ∃ n : ℕ, ∃ v : Fin 5 → K, (∀ i, ‖v i‖ ≤ 1) ∧
      (∀ i, jetShiftLine 0 v i =
        PowerSeries.C (w i) * (PowerSeries.C ((2 : K)^n) * PowerSeries.X)) ∧
      0 < ‖(2 : K)^n‖ ∧
      ∀ δ : K, ‖δ‖ < ‖(2 : K)^n‖ →
        ‖δ/(2 : K)^n‖ < 1 ∧ δ • w = (δ/(2 : K)^n) • v := by
  intro C w
  simpa using flex_normalize_jetShiftLine 0 w hp

end Q484.N28
