import Q484.Katz.Entry77MarkedLift

namespace Q484.Katz
open Q484.Division NumberField IsDedekindDomain

theorem entry77MarkedEmbeddings {Base K : Type} [Field Base] [NumberField Base]
    [NormedField K] [IsUltrametricDist K] [CompleteSpace K] [IsAlgClosed K]
    (F : Type) [Field F] [NumberField F] [Algebra Base F]
    (p : ℕ) [hp : Fact p.Prime] (σ : Base →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal σ hp.out hπ
    letI := markedPlace_liesOver σ hp.out hπ
    ∃ τ : ∀ _v : ↥(primesOverFinset (markedPlace σ) (𝓞 F)), F →+* K,
      (∀ v a, ‖τ v a‖ = receiveAbs F p (markedPlace σ) v a) ∧
      ∀ v a, τ v (algebraMap Base F a) = σ a := by
  letI := markedPlace_isMaximal σ hp.out hπ
  letI := markedPlace_liesOver σ hp.out hπ
  obtain ⟨lift, iso, compat⟩ := entry77MarkedLift F p σ hπ
  exact ⟨fun v => (lift v).comp (algebraMap F _),
    fun v x => (iso v (algebraMap F _ x)).trans (norm_valuedCompletion _ x), compat⟩

#print axioms entry77MarkedEmbeddings
end Q484.Katz
