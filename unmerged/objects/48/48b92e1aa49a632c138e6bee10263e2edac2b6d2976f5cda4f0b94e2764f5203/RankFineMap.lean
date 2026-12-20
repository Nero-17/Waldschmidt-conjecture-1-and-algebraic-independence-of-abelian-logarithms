import Mathlib

namespace Q484.Height
variable (p : ℕ) [Fact p.Prime] (I T : Type) [AddCommGroup T] [Module ℤ_[p] T]

noncomputable def rankFineMap : ((I → ℤ_[p]) × T) →ₗ[ℤ_[p]] (I → ℚ_[p]) :=
  (LinearMap.pi fun i => (Algebra.linearMap ℤ_[p] ℚ_[p]).comp
    (LinearMap.proj i)).comp (LinearMap.fst _ _ _)

@[simp] theorem rankFineMap_apply (x : (I → ℤ_[p]) × T) (i : I) :
    rankFineMap p I T x i = algebraMap ℤ_[p] ℚ_[p] (x.1 i) := rfl

theorem rankFineMap_clear [Fintype I] :
    ∀ v : I → ℚ_[p], ∃ (a : ℤ_[p]) (x : (I → ℤ_[p]) × T),
      a ≠ 0 ∧ rankFineMap p I T x = a • v := by
  intro v
  obtain ⟨a,ha⟩ := IsLocalization.exist_integer_multiples (nonZeroDivisors ℤ_[p]) Finset.univ v
  have h (i : I) : ∃ b : ℤ_[p], algebraMap ℤ_[p] ℚ_[p] b = a.val • v i :=
    ha i (Finset.mem_univ _)
  choose b hb using h
  exact ⟨a.val,(b,0),nonZeroDivisors.ne_zero a.property,funext hb⟩

theorem rankFineMap_zero_iff (x : (I → ℤ_[p]) × T) :
    rankFineMap p I T x = 0 ↔ x.1 = 0 := by
  constructor
  · intro h
    funext i
    apply IsFractionRing.injective ℤ_[p] ℚ_[p]
    rw [Pi.zero_apply,map_zero]
    exact congrFun h i
  · intro h
    ext i
    rw [rankFineMap_apply, h, Pi.zero_apply, map_zero, Pi.zero_apply]

#print axioms rankFineMap_clear
#print axioms rankFineMap_zero_iff
end Q484.Height
