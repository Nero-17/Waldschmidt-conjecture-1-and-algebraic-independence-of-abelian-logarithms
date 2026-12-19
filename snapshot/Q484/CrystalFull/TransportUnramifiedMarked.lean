import Q484.Crystal.TraceTransportPowerComplete
import Q484.CrystalFull.TransportLiftSquareDegree
namespace Q484.Crystal
open Q484.CrystalFull MvPowerSeries

theorem transport_unramified_marked {p : ℕ} [Fact p.Prime]
    {S k K : Type} [CommRing S] [Field k] [Finite k] [CharP k p]
    [NormedField K] [IsUltrametricDist K] [IsAdicComplete (Ideal.span {(p:S)}) S]
    (δ : S →+* k) (ker : RingHom.ker δ = Ideal.span {(p:S)})
    (β : S →+* traceTransportBall K) (inj : Function.Injective β)
    (hπ : ‖(p:K)‖ = 1/(p:ℝ)) :
    ∃ r : ℕ, Nat.card k = p^r ∧ 1 < p^r ∧
      (∀ x : S, x^(p^r)-x ∈ Ideal.span {(p:S)}) ∧ ¬ IsUnit (p:S) ∧
      IsAdicComplete (Ideal.span {(p:MvPowerSeries (Fin 5) S)}) (MvPowerSeries (Fin 5) S) ∧
      ¬ IsUnit (p:MvPowerSeries (Fin 5) S) ∧ ¬ IsUnit (p:traceTransportBall K) ∧
      (∀ x, ‖((traceTransportBall K).subtype.comp β) x‖ ≤ 1) ∧
      Function.Injective ((traceTransportBall K).subtype.comp β) ∧ 1 < (p:ℝ) := by
  obtain ⟨r,hr⟩ := transport_finite_degree p k
  obtain ⟨hq,hc⟩ := jetModelResidue δ ker hr
  have hf : ∀ x, ‖((traceTransportBall K).subtype.comp β) x‖ ≤ 1 :=
    fun x => (β x).property
  have hx := jetModelNonunit _ hf hπ
  exact ⟨r,hr,hq,hc,hx,trace_transport_power_complete S (Fin 5) p,
    jetModelSeriesNonunit _ hx,jetModelBallNonunit hπ,hf,
    fun _ _ h => inj (Subtype.ext h),jetModelPrime p⟩
#print axioms transport_unramified_marked
end Q484.Crystal
