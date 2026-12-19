import Q484.Crystal.LocalNodes23
import Q484.Crystal.LocalReceive23

namespace Q484.Crystal.NeroFirstCopy
open Q484.Division NumberField IsDedekindDomain MvPolynomial
open scoped Classical NumberField

theorem localNodesLift23 {L K ι W : Type} [Field L] [NumberField L]
    [NormedField K] [IsUltrametricDist K]
    (F : Type) [Field F] [NumberField F] [Algebra L F] [FiniteDimensional L F]
    (p : ℕ) [hp : Fact p.Prime]
    (τ : L →+* K) (hπ : ‖(p : K)‖ = (p : ℝ)⁻¹)
    (Γ : ι → fixedUniqueClosure τ) (A : W → MvPolynomial ι L) (origin : W → L)
    (heval : (fun w => eval₂Hom (fixedUniqueClosureMap τ) Γ (A w)) =
      fixedUniqueClosureMap τ ∘ origin) :
    letI := markedPlace_isMaximal τ hp.out hπ
    letI := markedPlace_liesOver τ hp.out hπ
    ∃ ρ : ∀ v, fixedUniqueClosure τ →+* receiveField F p (markedPlace τ) v,
      (∀ v x, ρ v (fixedUniqueClosureMap τ x) =
        algebraMap F (receiveField F p (markedPlace τ) v) (algebraMap L F x)) ∧
      ∀ v w, eval₂Hom ((algebraMap F (receiveField F p (markedPlace τ) v)).comp
        (algebraMap L F)) (ρ v ∘ Γ) (A w) =
        algebraMap F (receiveField F p (markedPlace τ) v) (algebraMap L F (origin w)) := by
  letI := markedPlace_isMaximal τ hp.out hπ
  letI := markedPlace_liesOver τ hp.out hπ
  exact localNodes23 F p (markedPlace τ) (fixedUniqueClosureMap τ) Γ A origin heval
    (localReceive23 F p τ hπ)

#print axioms localNodesLift23
end Q484.Crystal.NeroFirstCopy
