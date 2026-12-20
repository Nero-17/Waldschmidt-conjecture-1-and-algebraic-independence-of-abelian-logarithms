import Q484.Crystal.ExceptionAndreFamily
import Q484.Crystal.ExceptionAndreColumn

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem exceptionAndreAtThree
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    (∀ s : Finset α, s.Nonempty → ∃ x ∈ (⊥ : IntermediateField k K),
      ExceptionCanonicalSupply k N s 3 x) →
    ∀ i, (b i).dualBasis 0 (e i (w i 0)) ≠ 0 ∧
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∉
        Set.range (algebraMap k K) := by
  classical
  intro N supply
  have total : ∀ s : Finset α, ∃ x : K, x ∈ (⊥ : IntermediateField k K) ∧
      (s.Nonempty → ExceptionCanonicalSupply k N s 3 x) := by
    intro s
    by_cases hs : s.Nonempty
    · obtain ⟨x, hx, h⟩ := supply s hs
      exact ⟨x, hx, fun _ => h⟩
    · exact ⟨0, zero_mem _, fun h => (hs h).elim⟩
  choose x hx data using total
  have h := exceptionAndreFamily (prime := 3) k E H w b e u ha x data
  intro i
  exact ⟨fun z => h.2 i (Or.inl z) (hx {i}), fun z => h.2 i (Or.inr z) (hx {i})⟩

end Q484.Crystal
