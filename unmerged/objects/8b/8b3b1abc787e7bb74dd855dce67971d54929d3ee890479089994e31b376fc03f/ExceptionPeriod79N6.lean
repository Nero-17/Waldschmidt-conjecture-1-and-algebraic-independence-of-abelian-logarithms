import Q484.Crystal.ExceptionAndreN6
import Q484.Crystal.ExceptionIsogN6

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ γ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Apply the two required cases of the period lower bound to the
actual transported operators. Representatives need not be fixed in advance. -/
theorem exceptionPeriod79N6 [DecidableEq α] (p : ℕ) (cls : α → γ)
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    (p ≠ 3 → ∀ i j, cls i ≠ cls j → (5 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries N) {i,j})) →
    (p = 3 → ∀ i, (3 : Cardinal) ≤ Algebra.trdeg k (cmOperatorField k (N i))) →
    let exceptional := {i | (b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)}
    (cls '' exceptional).Subsingleton ∧ (p = 3 → exceptional = ∅) := by
  intro N pair single exceptional
  have bound (i : α) (hi : i ∈ exceptional) :
      Algebra.trdeg k (cmOperatorField k (N i)) ≤ 2 :=
    exceptionAndreN6 k (w i) (b i) (e i) (u i) (ha i) hi
  have none (hp : p = 3) (i : α) (hi : i ∈ exceptional) : False :=
    (by norm_num : ¬ (3 : Cardinal) ≤ 2) ((single hp i).trans (bound i hi))
  constructor
  · rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
    by_cases hp : p = 3
    · exact (none hp i hi).elim
    exact exceptionIsogN6 k N cls (pair hp) i j (bound i hi) (bound j hj)
  · intro hp
    exact Set.eq_empty_iff_forall_notMem.mpr (none hp)

#print axioms exceptionPeriod79N6
end Q484.Crystal
