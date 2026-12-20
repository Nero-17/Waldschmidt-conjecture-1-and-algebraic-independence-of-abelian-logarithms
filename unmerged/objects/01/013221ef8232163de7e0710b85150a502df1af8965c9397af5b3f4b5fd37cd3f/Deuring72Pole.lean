import Q484.Crystal.RatParameter

namespace Q484.Crystal

private theorem deuring72_extend_algebraic {U K L : Type*} [Field U] [Field K] [Field L]
    [Algebra U K] [Algebra U L] [Algebra.IsAlgebraic U K] [IsAlgClosed L] :
    Nonempty (K →ₐ[U] L) := ⟨IsAlgClosed.lift⟩

theorem deuring72_pole_embedding {k K L : Type*} [Field k] [Field K] [Field L]
    [Algebra k K] [Algebra k L] [IsAlgClosed L]
    (j : K) (t : L) (hj : Transcendental k j) (ht : Transcendental k t)
    (ha : Algebra.IsAlgebraic (IntermediateField.adjoin k ({j} : Set K)) K) :
    ∃ f : K →ₐ[k] L, f j = t := by
  obtain ⟨d,hd⟩ := ratParameter_hom t ht
  let U := IntermediateField.adjoin k ({j} : Set K)
  let b : RatFunc k ≃ₐ[k] U := RatFunc.algEquivOfTranscendental j hj
  let h : U →ₐ[k] L := d.comp b.symm.toAlgHom
  letI : Algebra U L := h.toRingHom.toAlgebra
  letI : IsScalarTower k U L := IsScalarTower.of_algebraMap_eq fun c => (h.commutes c).symm
  letI : Algebra.IsAlgebraic U K := ha
  obtain ⟨f⟩ := deuring72_extend_algebraic (U := U) (K := K) (L := L)
  have hx : algebraMap U K (b RatFunc.X) = j := RatFunc.algEquivOfTranscendental_X j hj
  refine ⟨f.restrictScalars k, ?_⟩
  change f j = t
  rw [← hx, f.commutes]
  change d (b.symm (b RatFunc.X)) = t
  rw [b.symm_apply_apply, hd]

#print axioms deuring72_pole_embedding
end Q484.Crystal
