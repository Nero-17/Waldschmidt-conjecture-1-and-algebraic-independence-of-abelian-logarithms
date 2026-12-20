import Q484.HeightComplex.PeriodDomain
import Q484.HeightComplex.PoleGap
import Q484.HeightComplex.FactorModeElliptic
import Q484.HeightComplex.PrincipalModeData

namespace Q484.Height
open ComplexFactor MarkedProjection
theorem hpModeData {I : Type} [Fintype I] {K : I → Type} {n : ℕ}
    (E : EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (Λ η : ℤ × ℤ →+ ℂ) (b : I → Fin 2 → ℂ) (γ : ∀ i, K i → ℂ)
    (periods : FW.Periods) (S : I → Finset ℂ)
    (sigma : SigmaPeriods E.S Λ η) (period_eq : ∀ k, Λ k = FW.period periods k)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period periods k)
    (origin : ∀ i, 0 ∈ S i) (marks : ∀ i j, -E.q i j ∈ S i)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period periods k → u = v) :
    Nonempty (FW.ModeData E e (analyticMatrix e (twistPeriods Λ η) b γ) periods S) := by
  obtain ⟨D,hD,rep⟩ := hpPeriodDomain periods
  obtain ⟨gap,hgap,sep⟩ := hpPoleGap periods S distinct
  refine ⟨⟨Λ,η,sigma,?_,period_eq,zeros,origin,marks,D,hD,?_,gap,hgap,sep⟩⟩
  · intro i r j
    have h := analytic_period e (twistPeriods Λ η) b γ i r j
    fin_cases r <;> exact h
  · intro z
    obtain ⟨k,hk⟩ := rep z
    exact ⟨k,by rw [period_eq]; exact hk⟩
#print axioms hpModeData
end Q484.Height
