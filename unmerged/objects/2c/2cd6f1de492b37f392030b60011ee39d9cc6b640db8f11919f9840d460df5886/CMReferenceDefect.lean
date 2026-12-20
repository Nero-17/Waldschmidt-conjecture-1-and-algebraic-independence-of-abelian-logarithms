import Q484.Crystal.DefectSubadd

namespace Q484.JointCrystal
open Q484.Crystal Cardinal
variable {k K : Type} [Field k] [Field K] [Algebra k K]

theorem cmReferenceDefect {ι : Type*} (F : ι → IntermediateField k K)
    (pairs : ∀ x y, x ≠ y → 5 ≤ Algebra.trdeg k ↥(F x ⊔ F y))
    {x y : ι} (hx : Algebra.trdeg k (F x) < 3) (hy : Algebra.trdeg k (F y) < 3) :
    x = y := by
  by_contra h
  have small : ∀ a : Cardinal, a < 3 → a ≤ 2 := by
    intro a ha
    have hf : a < ℵ₀ := ha.trans (by exact_mod_cast (Cardinal.natCast_lt_aleph0 (n := 3)))
    rw [← Cardinal.cast_toNat_of_lt_aleph0 hf] at ha ⊢
    exact_mod_cast Nat.le_of_lt_succ (show a.toNat < 3 by exact_mod_cast ha)
  have bad := (pairs x y h).trans ((defect_subadd k (F x) (F y)).trans
    (add_le_add (small _ hx) (small _ hy)))
  exact (by norm_num : ¬ (5 : ℕ) ≤ 2 + 2) (by exact_mod_cast bad)

#print axioms cmReferenceDefect
end Q484.JointCrystal
