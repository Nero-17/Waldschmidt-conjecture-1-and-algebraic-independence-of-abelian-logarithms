import Q484.Crystal.ExceptionPeriod79N6
import Q484.Crystal.ExceptionSingleN6
import Q484.Crystal.ExceptionPairSupplyN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPeriodSupplyN6 [DecidableEq α] (p : ℕ) [Fact p.Prime] (cls : α → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    (p ≠ 3 → ∀ i j, cls i ≠ cls j → ∃ x, ExceptionCanonicalSupply k N {i,j} p x) →
    (p = 3 → ∀ i, ∃ x ∈ (⊥ : IntermediateField k K), ExceptionCanonicalSupply k N {i} 3 x) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    (cls '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N pair single
  exact exceptionPeriod79N6 k p cls E H w b e u ha
    (fun hp => exceptionPairSupplyN6 k N cls (p:=p) (pair hp))
    (fun hp => exceptionSingleN6 k N (single hp))

#print axioms exceptionPeriodSupplyN6
end Q484.Crystal
