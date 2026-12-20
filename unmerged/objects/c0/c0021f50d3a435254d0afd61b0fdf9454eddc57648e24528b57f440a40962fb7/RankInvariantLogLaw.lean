import Q484.HeightFull.RankInvariantLog
import Q484.HeightFull.RankParameterDerivative
import Q484.HeightFull.RankAnalyticLogLaw

namespace Q484.Height
open Filter Topology Q484.Signed

variable {p : ℕ} [Fact p.Prime] {E : WeierstrassCurve ℚ_[p]} {P : PowerSeries ℚ_[p]}
    (d : SigmaFormalChart E P) (L : ℚ_[p] → ℚ_[p])

/-- The primitive of the invariant differential in the completed-square
parameter is inverse to the normalized analytic chart. -/
theorem rankInvariantLog (hl : AnalyticAt ℚ_[p] L 0) (hz : L 0 = 0) :
    let a := bernardiAnalyticBuild d
    (∀ᶠ x in 𝓝 0, deriv L (a.t x) *
      (1 - E.a₂*(a.t x)^2 - 2*E.a₄*a.t x*a.w x - 3*E.a₆*(a.w x)^2) = 1) →
    ∀ᶠ x in 𝓝 0, L (a.t x) = x := by
  intro a hd
  apply rankInvariantLogOfDerivative d L hl hz
  filter_upwards [hd,rankParameterDerivative d] with x hx h
  rw [h.deriv]
  exact hx

theorem rankInvariantLogLaw (hl : AnalyticAt ℚ_[p] L 0) (hz : L 0 = 0)
    (F : ℚ_[p] → ℚ_[p] → ℚ_[p])
    (hF : Tendsto (fun z : ℚ_[p] × ℚ_[p] => F z.1 z.2) (𝓝 0) (𝓝 0))
    (add : ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, L (F z.1 z.2) = L z.1 + L z.2) :
    let a := bernardiAnalyticBuild d
    (∀ᶠ x in 𝓝 0, deriv L (a.t x) *
      (1 - E.a₂*(a.t x)^2 - 2*E.a₄*a.t x*a.w x - 3*E.a₆*(a.w x)^2) = 1) →
    L =ᶠ[𝓝 0] bernardiInverseT p d ∧
    ∀ᶠ z : ℚ_[p] × ℚ_[p] in 𝓝 0, bernardiInverseT p d (F z.1 z.2) =
      bernardiInverseT p d z.1 + bernardiInverseT p d z.2 := by
  intro _ h
  have hi := rankInvariantLog d L hl hz h
  exact ⟨rankAnalyticLogUnique p d L hi, rankAnalyticLogLaw p d L hi F hF add⟩

#print axioms rankInvariantLog
#print axioms rankInvariantLogLaw
end Q484.Height
