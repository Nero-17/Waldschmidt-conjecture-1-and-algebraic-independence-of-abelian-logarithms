import Mathlib

namespace Q484.JointCrystal
open Cardinal Algebra

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 1100000
theorem cmReferenceRank {k K ι : Type*} [Field k] [Field K] [Algebra k K] [Fintype ι]
    (F : IntermediateField k K) (x : ι → K) (ha : ∀ i, IsAlgebraic F (x i))
    (hi : AlgebraicIndependent k x) :
    (Fintype.card ι : Cardinal) ≤ Algebra.trdeg k F := by
  let y : ι → algebraicClosure F K := fun i => ⟨x i, mem_algebraicClosure_iff.mpr (ha i)⟩
  have hy : AlgebraicIndependent k y :=
    AlgebraicIndependent.of_comp ((algebraicClosure F K).val.restrictScalars k) hi
  have h := hy.lift_cardinalMk_le_trdeg
  rw [← trdeg_add_eq k F, trdeg_eq_zero F (algebraicClosure F K), add_zero,
    Cardinal.mk_fintype, Cardinal.lift_natCast] at h
  exact Cardinal.lift_le.mp (by simpa using h)

#print axioms cmReferenceRank
end Q484.JointCrystal
