import Q484.Crystal.ExceptionAndreFamily
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal Module
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem andreThreeEmpty
    (E H : α → Type) [∀ i, AddCommGroup (E i)] [∀ i, Module K (E i)]
    [∀ i, AddCommGroup (H i)] [∀ i, Module K (H i)]
    (w : ∀ i, Basis (Fin 2) K (E i)) (b : ∀ i, Basis (Fin 2) K (H i))
    (e : ∀ i, E i ≃ₗ[K] H i) (u : ∀ i, κ → Module.End K (H i))
    (ha : ∀ i d a c, LinearMap.toMatrix (b i) (b i) (u i d) a c ∈ Set.range (algebraMap k K)) :
    let N := fun i d => LinearMap.toMatrix (w i) (w i)
      ((e i).symm.toLinearMap.comp ((u i d).comp (e i).toLinearMap))
    (∀ s : Finset α, s.Nonempty →
      ∃ z ∈ (⊥ : IntermediateField k K), ExceptionCanonicalSupply k N s 3 z) →
    ∀ i, ¬ ((b i).dualBasis 0 (e i (w i 0)) = 0 ∨
      (b i).dualBasis 1 (e i (w i 0)) / (b i).dualBasis 0 (e i (w i 0)) ∈
        Set.range (algebraMap k K)) := by
  classical
  intro N supply
  have all (s : Finset α) : ∃ z ∈ (⊥ : IntermediateField k K),
      s.Nonempty → ExceptionCanonicalSupply k N s 3 z := by
    by_cases hs : s.Nonempty
    · obtain ⟨z, hz, he⟩ := supply s hs
      exact ⟨z, hz, fun _ => he⟩
    · exact ⟨0, zero_mem _, fun h => (hs h).elim⟩
  choose x hx hs using all
  letI : Fact (Nat.Prime 3) := ⟨by norm_num⟩
  intro i hi
  exact (exceptionAndreFamily k (prime := 3) E H w b e u ha x hs).2 i hi (hx {i})
end Q484.Crystal
