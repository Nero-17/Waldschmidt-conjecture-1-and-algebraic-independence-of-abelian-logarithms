import Q484.Crystal.DefectSubadd
import Q484.Crystal.CMTrdeg

namespace Q484.JointCrystal
open Q484.Crystal
variable {k K : Type} [Field k] [Field K] [Algebra k K]
  (F : IntermediateField k K) (x : K) {s : ℕ}

theorem cmReferenceCost
    (h : ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k ↥(F ⊔ IntermediateField.adjoin k {x})) :
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F + 1 := by
  exact h.trans ((defect_subadd k F (IntermediateField.adjoin k {x})).trans
    (add_le_add_right (cm_subfield_trdeg x (IntermediateField.adjoin k {x}) le_rfl) _))

theorem cmReferenceCostOfMem (hx : x ∈ F)
    (h : ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k ↥(F ⊔ IntermediateField.adjoin k {x})) :
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F := by
  have hle : IntermediateField.adjoin k {x} ≤ F :=
    IntermediateField.adjoin_le_iff.mpr (Set.singleton_subset_iff.mpr hx)
  rwa [sup_eq_left.mpr hle] at h

end Q484.JointCrystal
