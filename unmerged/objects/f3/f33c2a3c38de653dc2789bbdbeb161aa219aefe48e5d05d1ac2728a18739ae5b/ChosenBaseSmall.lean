import Q484.HeightFull.ChosenUniformShrink
import Q484.HeightFull.ChosenActualSmall
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.HeightDisk Q484.Crystal MvPolynomial
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true

theorem chosenBaseSmall {B : Type} [Field B] [NumberField B] (g₂ : B) (p : ℕ) [Fact p.Prime] :
    ∃ b : ℕ, 0 < b ∧
    ∀ {I J F K : Type} [Field F] [CharZero F] [Algebra B F] [NormedField K] [CharZero K]
      [CompleteSpace K] [IsUltrametricDist K] [NormedAlgebra ℚ_[p] K] {d : ℕ}
      (x : ChosenGenerator I J → F) (σ : F →+* K) (n : ℕ)
      (u : Fin d → Col I J → K) (z : MarkParam I J → K) (X₀ : I → B)
      (row col : J → I) (j : J) (S : PowerSeries F) (sign : Bool)
      (w : Fin 3 → MvPowerSeries (Fin d) K),
    ‖z (.inl (.inl (col j,0)))‖ ≤ ((p:ℝ)^(b+15))⁻¹ →
    ‖σ (x (.inl ()))‖ ≤ 1 →
    ‖(n:K) * z (.inl (.inr j))‖ ≤ ((p:ℝ)^6)⁻¹ →
    UnitBound ((p:ℝ)^5) (PowerSeries.map σ (if sign then S else S⁻¹)) →
    let c := fun i => (algebraMap B F (X₀ i))⁻¹
    let g := algebraMap B F g₂
    let φ := chosenActualMap x σ n g u z c
    let W := directPsiShift (J:=J) n g (row j)
    (∀ s, chosenTotalSums (PowerSeries.map φ (W s)) (w s)) →
    (∀ s h, ‖MvPowerSeries.constantCoeff (PowerSeries.coeff h (PowerSeries.map φ (W s)))‖ ≤ (p:ℝ)^6) →
    chosenTotalSums (PowerSeries.map φ (psiCorrection g n row col S j sign))
      (chosenActualCorrection x σ n g u z c col j S sign w) := by
  obtain ⟨b,hb,_,_,hc⟩ := chosenKernelBase g₂ p
  refine ⟨b,hb,?_⟩
  intro I J F K _ _ _ _ _ _ _ _ d x σ n u z X₀ row col j S sign w hq hx hg hS c g φ W hw hW
  exact chosenActualSmall x σ n g u z c row col j p b S sign w
    (hc (algebraMap B F) σ) hq hx hg hS hw hW

#print axioms chosenBaseSmall
end
end Q484.Signed.Direct
