import Q484.Crystal.ExceptionPrimeBranches
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

theorem actual29_generated {D : Type} [Ring D]
    (ρ : D →+* Matrix (Fin 2) (Fin 2) K) (S : Set D)
    (hS : ∀ d ∈ S, ∀ i j, ρ d i j ∈ Set.range (algebraMap k K))
    (j : D) (hj : j ∈ Subring.closure S) :
    ρ j 0 1 ∈ (⊥ : IntermediateField k K) := by
  have hall : ∀ i l, ρ j i l ∈ (⊥ : IntermediateField k K) := by
    induction hj using Subring.closure_induction with
    | mem d hd =>
        intro i l
        obtain ⟨x, hx⟩ := hS d hd i l
        rw [← hx]
        exact (⊥ : IntermediateField k K).algebraMap_mem x
    | zero =>
        intro i l
        rw [map_zero, Matrix.zero_apply]
        exact zero_mem _
    | one =>
        intro i l
        rw [map_one, Matrix.one_apply]
        split
        · exact one_mem _
        · exact zero_mem _
    | add d e _ _ hd he =>
        intro i l
        rw [map_add, Matrix.add_apply]
        exact add_mem (hd i l) (he i l)
    | neg d _ hd =>
        intro i l
        rw [map_neg, Matrix.neg_apply]
        exact neg_mem (hd i l)
    | mul d e _ _ hd he =>
        intro i l
        rw [map_mul, Matrix.mul_apply]
        exact (⊥ : IntermediateField k K).sum_mem
          (fun t _ => mul_mem (hd i t) (he t l))
  exact hall 0 1

theorem actual29_generated_degrees (N : α → κ → Frame K)
    {D : Type} [Ring D] (ρ : D →+* Matrix (Fin 2) (Fin 2) K) (S : Set D)
    (hS : ∀ d ∈ S, ∀ i j, ρ d i j ∈ Set.range (algebraMap k K))
    (supply : ∀ s : Finset α, s.Nonempty → ∃ j ∈ Subring.closure S,
      ExceptionCanonicalSupply k N s 3 (ρ j 0 1)) :
    ∀ s : Finset α, s.Nonempty →
      Algebra.trdeg k (periodField k (endoEntries N) s) = ((3 * s.card : ℕ) : Cardinal) := by
  refine (exceptionAtThree k N ?_).1
  intro s hs
  obtain ⟨j,hj,hd⟩ := supply s hs
  exact ⟨_,actual29_generated k ρ S hS j hj,hd⟩
end Q484.Crystal
