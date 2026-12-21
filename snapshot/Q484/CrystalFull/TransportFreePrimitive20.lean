import Q484.CrystalFull.TransportFreeDerivative
import Q484.CrystalFull.TransportFreeDual
import Q484.CrystalFull.TransportFreeEvalRepr
import Q484.CrystalFull.TransportFreeRepr
import Q484.CrystalFull.TransportFreeShift
import Q484.CrystalFull.TransportFreeSpan
namespace Q484.CrystalFull
open Q484.Crystal DividedPowerAlgebra
variable {U : Type*} [CommRing U] {I : Ideal U}

theorem freePrimitiveExistsUnique (d : DividedPowers I) (c : U) (z : DividedPowerAlgebra U U) :
    ∃! y, freeEval d 0 I.zero_mem y = c ∧ (transportFreeDerivative U).choose y = z := by
  let δ := (transportFreeDerivative U).choose
  have hd : ∀ n, δ (dp U (n+1) (1:U)) = dp U n (1:U) :=
    (transportFreeDerivative U).choose_spec
  obtain ⟨e,he⟩ := transportFreeRepr (transportFreeSpan U)
    (evalCoef δ (freeEval d 0 I.zero_mem)) (freeDual_dp d δ hd)
  have hε (y : DividedPowerAlgebra U U) : freeEval d 0 I.zero_mem y = e y 0 := by
    rw [← freeEval_repr d e he 0 I.zero_mem, pdEvaluate, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_eq_single 0]
    · rw [d.dpow_zero I.zero_mem, smul_eq_mul, mul_one]
    · intro n _ hn
      rw [d.dpow_eval_zero hn, smul_zero]
    · intro h
      rw [Finsupp.notMem_support_iff.mp h, zero_smul]
  have shift := transportFreeShift δ hd e he
  change ∃! y, freeEval d 0 I.zero_mem y = c ∧ δ y = z
  refine ⟨e.symm (pdPrimitive (e z) + Finsupp.single 0 c), ⟨?_, ?_⟩, ?_⟩
  · rw [hε, e.apply_symm_apply]
    simp
  · apply e.injective
    rw [← shift, e.apply_symm_apply]
    ext n
    simp
  · rintro y ⟨hy, hδ⟩
    apply e.injective
    rw [e.apply_symm_apply, ← hδ, ← shift, pdPrimitive_diff, ← hε, hy, sub_add_cancel]

#print axioms freePrimitiveExistsUnique
end Q484.CrystalFull
