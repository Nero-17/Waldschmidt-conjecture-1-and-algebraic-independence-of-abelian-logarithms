import Q484.SingleCrystal.ChainManyModeData

namespace Q484.Height
open ComplexFactor MarkedProjection

theorem hpManyModeData {I : Type} {K : I → Type} {n : ℕ}
    (E : I → EllipticChart K) (e : AnalyticIndex K ≃ Fin n)
    (P₀ : Matrix (Fin n) (Fin n) ℂ) (Λ η : I → ℤ × ℤ →+ ℂ)
    (periods : I → FW.Periods) (S : I → Finset ℂ)
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (columns : ∀ i (r : Fin 2) (j : Fin n),
      P₀ j (e (some (.inl (i,r)))) =
        (if j = e (some (.inl (i,0))) then Λ i (if r = 0 then (1,0) else (0,1)) else 0) +
        (if j = e (some (.inl (i,1))) then η i (if r = 0 then (1,0) else (0,1)) else 0))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    (origin : ∀ i, 0 ∈ S i) (marks : ∀ i j, -(E i).q i j ∈ S i)
    (distinct : ∀ i, ∀ u ∈ S i, ∀ v ∈ S i, ∀ k, u-v = FW.period (periods i) k → u = v) :
    Nonempty (FW.ManyModeData E e P₀ periods S) := by
  choose D hD rep using fun i => hpPeriodDomain (periods i)
  choose gap hgap sep using fun i => hpPoleGap (periods i) (fun _ : Unit => S i)
    (fun _ => distinct i)
  refine ⟨⟨Λ,η,sigma,columns,period_eq,zeros,origin,marks,D,hD,?_,gap,hgap,fun i => sep i ()⟩⟩
  intro i z
  obtain ⟨k,hk⟩ := rep i z
  exact ⟨k,by rw [period_eq]; exact hk⟩

#print axioms hpManyModeData
end Q484.Height
