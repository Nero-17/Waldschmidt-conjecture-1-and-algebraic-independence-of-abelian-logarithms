import Q484.Signed.CMBaseClosure
import Q484.Division.ReceivePadic

namespace Q484.ReceivingFull
open Q484.Signed Q484.Division NumberField IsDedekindDomain
open scoped NumberField

theorem chosen_incl_padic {Base F K Z : Type} [Field Base] [NumberField Base]
    [Field F] [NumberField F] [Algebra Base F]
    [NontriviallyNormedField K] [CharZero K] {p : ℕ} [Fact p.Prime]
    [NormedAlgebra ℚ_[p] K] {σ : Base →ₐ[ℚ] K}
    {place : Ideal (𝓞 Base)} [place.IsMaximal] [place.LiesOver (Ideal.span {(p : ℤ)})]
    (incl : ∀ v, ↥(cmBaseClosure p σ) →+* receiveField F p place v)
    (iso : ∀ v, Isometry (incl v)) (x : Z → ℚ_[p]) (v : ↥(primesOverFinset place (𝓞 F))) :
    incl v ∘ (algebraMap ℚ_[p] (cmBaseClosure p σ) ∘ x) =
      algebraMap ℚ_[p] (receiveField F p place v) ∘ x := by
  have compat (y : ℚ_[p]) : incl v (algebraMap ℚ_[p] (cmBaseClosure p σ) y) =
      algebraMap ℚ_[p] (receiveField F p place v) y := by
    refine DenseRange.induction_on (Padic.denseRange_ratCast p) y
      (isClosed_eq ((iso v).continuous.comp (continuous_algebraMap ℚ_[p] (cmBaseClosure p σ)))
        (continuous_algebraMap ℚ_[p] (receiveField F p place v))) ?_
    intro a
    simp
  exact funext fun i => compat (x i)

#print axioms chosen_incl_padic
end Q484.ReceivingFull
