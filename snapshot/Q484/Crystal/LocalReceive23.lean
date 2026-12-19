import Q484.Crystal.ExceptionNeroFixedUniqueClosure
import Q484.Crystal.ExceptionNeroFixedUniqueExtend
import Q484.Crystal.ExceptionNeroFixedUniqueDVR

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division NumberField IsDedekindDomain

theorem localReceive23 {L K : Type} [Field L] [NumberField L]
    [NormedField K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra L F]
    (p : ℕ) [hp : Fact p.Prime]
    (τ : L →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹) :
    letI := markedPlace_isMaximal τ hp.out hπ
    letI := markedPlace_liesOver τ hp.out hπ
    ∀ v : ↥(primesOverFinset (markedPlace τ) (𝓞 F)),
      ∃ ρ : fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v,
        ∀ x, ρ (fixedUniqueClosureMap τ x) =
          algebraMap F _ (algebraMap L F x) := by
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  intro v
  obtain ⟨ρ, _, hρ⟩ := fixedUniqueExtend (fixedUniqueClosureMap τ)
    ((algebraMap F (receiveField F p (markedPlace τ) v)).comp (algebraMap L F))
    (fixedUniqueClosureMap_dense τ) (fun x => fixedUniqueDVR F p τ hπ v x)
  exact ⟨ρ, hρ⟩

#print axioms localReceive23
end Q484.Crystal.NeroFirstCopy
