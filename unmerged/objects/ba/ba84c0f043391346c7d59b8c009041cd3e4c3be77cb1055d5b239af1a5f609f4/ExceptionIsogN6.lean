import Q484.Crystal.ExceptionPrimeBranches
import Q484.Crystal.DefectSubadd

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal

/-- Use the two actual exceptional curves as representatives. The family
may contain repetitions of a geometric isogeny class. -/
theorem exceptionIsogN6 {K α κ γ : Type} [Field K]
    (k : Type) [Field k] [Algebra k K]
    (N : α → κ → Frame K) (cls : α → γ) [DecidableEq α]
    (lower : ∀ i j, cls i ≠ cls j → (5 : Cardinal) ≤
      Algebra.trdeg k (periodField k (endoEntries N) {i,j}))
    (i j : α) (hi : Algebra.trdeg k (cmOperatorField k (N i)) ≤ 2)
    (hj : Algebra.trdeg k (cmOperatorField k (N j)) ≤ 2) : cls i = cls j := by
  by_contra h
  have low := lower i j h
  have single (a : α) :
      periodField k (endoEntries N) {a} = cmOperatorField k (N a) := by
    have he : (⋃ b ∈ ({a} : Finset α), endoEntries N b) = endoEntries N a := by
      ext x
      simp
    rw [periodField, he]
    rfl
  have pair : ({i,j} : Finset α) = {i} ∪ ({j} : Finset α) := by
    ext x
    simp
  rw [pair, periodField_union, single, single] at low
  have bound : (5 : Cardinal) ≤ 2 + 2 :=
    low.trans ((defect_subadd k _ _).trans (add_le_add hi hj))
  norm_num at bound

#print axioms exceptionIsogN6
end Q484.Crystal
