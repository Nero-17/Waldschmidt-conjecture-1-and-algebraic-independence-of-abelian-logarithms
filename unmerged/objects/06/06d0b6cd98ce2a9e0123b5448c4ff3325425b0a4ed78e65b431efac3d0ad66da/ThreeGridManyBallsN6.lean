import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.FourierCut.CoordinateBall
import Q484.FourierCut.Polynomial
namespace Q484.ChartPhysical
open Q484.FourierCut
open scoped PeriodPair
theorem threeGridManyBallsN6 {ι : Type} [Fintype ι] {d : ℕ}
    (pp : ι → PeriodPair) (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    {Ω : Set (Fin d → ℝ)} {η : ℝ}
    (hΩ : Bornology.IsBounded Ω) (hη : 0 < η)
    (hc : ∀ x ∈ Ω, ∀ i, z i (fun j => (x j : ℂ)) ∉ (pp i).lattice) :
    ∃ ρ W : ℝ, 0 < ρ ∧ 1 ≤ W ∧ generatorBalls (threeGridManyVectorN6 pp z w) Ω η ρ W := by
  exact uniformCoordinateBall hΩ hη (threeGridManyVectorN6 pp z w)
    (fun x hx => threeGridManyVectorN6Analytic pp z w _ (hc x hx))
#print axioms threeGridManyBallsN6
end Q484.ChartPhysical
