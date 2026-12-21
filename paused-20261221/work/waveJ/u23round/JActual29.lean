import Q484.Crystal.ExceptionPrimeBranches
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal
variable {K α κ : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]
variable (N : α → κ → Frame K)
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem threeDisjointDegrees [DecidableEq α]
    (supply : ∀ s : Finset α, s.Nonempty →
      ∃ x ∈ (⊥ : IntermediateField k K), ExceptionCanonicalSupply k N s 3 x)
    (s t : Finset α) (hs : s.Nonempty) (ht : t.Nonempty) (hd : Disjoint s t) :
    Algebra.trdeg k (periodField k (endoEntries N) (s ∪ t)) =
      Algebra.trdeg k (periodField k (endoEntries N) s) +
      Algebra.trdeg k (periodField k (endoEntries N) t) := by
  have full := (exceptionAtThree k N supply).1
  have hu : (s ∪ t).Nonempty := by
    obtain ⟨i, hi⟩ := hs
    exact ⟨i, Finset.mem_union.mpr (Or.inl hi)⟩
  rw [full (s ∪ t) hu, full s hs, full t ht, Finset.card_union_of_disjoint hd,
    Nat.mul_add, Nat.cast_add]
end Q484.Crystal
