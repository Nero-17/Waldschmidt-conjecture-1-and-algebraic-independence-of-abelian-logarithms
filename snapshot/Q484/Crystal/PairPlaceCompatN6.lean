import Q484.Katz.Entry77MarkedLift

namespace Q484.Crystal
open Q484.Division NumberField IsDedekindDomain

/-- One marked ideal for all the finite extensions used by the guard. -/
theorem pairPlaceCompatN6 {F K : Type} [Field F] [NumberField F]
    (p : ℕ) [hp : Fact p.Prime] [NormedField K] [IsUltrametricDist K]
    [CharZero K] [CompleteSpace K] [IsAlgClosed K] [NormedAlgebra ℚ_[p] K]
    (σ : F →+* K) :
    ∃ (place : Ideal (𝓞 F)) (_ : place.IsMaximal)
      (_ : place.LiesOver (Ideal.span {(p : ℤ)})),
      place = markedPlace σ ∧
      (∀ x : 𝓞 F, x ∈ place ↔ ‖σ (algebraMap (𝓞 F) F x)‖ < 1) ∧
      ∀ (L : Type) [Field L] [NumberField L] [Algebra F L],
        ∃ (lift : ∀ v, receiveField L p place v →+* K),
        (∀ v x, ‖lift v x‖ = ‖x‖) ∧
        ∀ v a, lift v (algebraMap L _ (algebraMap F L a)) = σ a := by
  have hn : ‖(p : K)‖ = (p : ℝ)⁻¹ := by
    rw [← map_natCast (algebraMap ℚ_[p] K) p, norm_algebraMap', Padic.norm_p]
  letI := markedPlace_isMaximal σ hp.out hn
  letI := markedPlace_liesOver σ hp.out hn
  refine ⟨markedPlace σ, inferInstance, inferInstance, rfl, mem_markedPlace σ, ?_⟩
  intro L _ _ _
  exact Q484.Katz.entry77MarkedLift L p σ hn

#print axioms pairPlaceCompatN6
end Q484.Crystal
