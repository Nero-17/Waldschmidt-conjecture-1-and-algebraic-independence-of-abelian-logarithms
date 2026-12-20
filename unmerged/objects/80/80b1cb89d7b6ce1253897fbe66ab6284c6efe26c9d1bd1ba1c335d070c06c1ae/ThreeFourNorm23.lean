import Q484.Division.Receive

namespace Q484.ChartPhysical
open NumberField IsDedekindDomain Q484.Division
open scoped Classical

theorem threeFourNorm23 {K F Cp : Type} [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F]
    [NontriviallyNormedField Cp] [Algebra K Cp]
    (p : ℕ) [Fact p.Prime] (place : Ideal (𝓞 K)) [place.IsMaximal]
    [place.LiesOver (Ideal.span {(p : ℤ)})]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[K] Cp))
    (lift : ∀ w, receiveField F p place w →+* Cp)
    (hlift : ∀ w, Isometry (lift w))
    (hcompat : ∀ w a, lift w (algebraMap F (receiveField F p place w) a) = σ w a) :
    ∀ w a, ‖σ w a‖ = ‖algebraMap F (receiveField F p place w) a‖ := by
  intro w a
  have h := (hlift w).dist_eq (algebraMap F (receiveField F p place w) a) 0
  rw [map_zero, dist_zero_right, dist_zero_right, hcompat] at h
  exact h

#print axioms threeFourNorm23
end Q484.ChartPhysical
