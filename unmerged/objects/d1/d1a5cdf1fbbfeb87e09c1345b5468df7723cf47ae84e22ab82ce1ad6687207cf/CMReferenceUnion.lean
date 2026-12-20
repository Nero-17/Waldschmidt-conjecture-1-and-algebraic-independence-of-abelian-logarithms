import Mathlib
namespace Q484.JointCrystal
open Cardinal
set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 300000
set_option synthInstance.maxHeartbeats 140000
theorem cmReferenceUnion {k K : Type*} [Field k] [Field K] [Algebra k K] {s : ℕ}
    (F : Fin s → IntermediateField k K) (h : ∀ i, Algebra.trdeg k (F i) ≤ 3) :
    Algebra.trdeg k ↥(⨆ i, F i) ≤ ((3*s : ℕ) : Cardinal) := by
  classical
  let E := ⨆ i, F i
  let S : Set E := {x | ∃ i, x.val ∈ F i}
  let A := IntermediateField.adjoin k S
  have ht : A = ⊤ := by
    have he : E ≤ A.map E.val := by
      refine iSup_le fun i x hx => ?_
      let y : E := ⟨x, (le_iSup F i : F i ≤ E) hx⟩
      exact ⟨y, IntermediateField.subset_adjoin k S (show y ∈ S from ⟨i,hx⟩),rfl⟩
    apply top_unique
    intro x _
    obtain ⟨y,hy,ey⟩ := he x.property
    exact (E.val.injective ey) ▸ hy
  haveI : Algebra.IsAlgebraic (Algebra.adjoin k S) E := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    change Algebra.IsAlgebraic A E
    rw [ht]
    infer_instance
  obtain ⟨t,hs,hb⟩ := exists_isTranscendenceBasis_subset (R := k) S
  let T : Fin s → Set E := fun i => {x | x ∈ t ∧ x.val ∈ F i}
  have cover : t ⊆ ⋃ i, T i := by
    intro x hx
    obtain ⟨i,hi⟩ := hs hx
    exact Set.mem_iUnion.mpr ⟨i,hx,hi⟩
  have bound (i : Fin s) : #(T i) ≤ 3 := by
    let y : T i → F i := fun x => ⟨x.val.val,x.property.2⟩
    have hy : AlgebraicIndependent k y := by
      apply AlgebraicIndependent.of_comp (F i).val
      have hi := hb.1.mono (show T i ⊆ t from fun _ hx => hx.1)
      have hz : AlgebraicIndependent k (E.val ∘ (Subtype.val : T i → E)) := hi.map' E.val.injective
      exact hz
    exact hy.cardinalMk_le_trdeg.trans (h i)
  change Algebra.trdeg k E ≤ _
  rw [← hb.cardinalMk_eq_trdeg]
  refine (Cardinal.mk_le_mk_of_subset cover).trans ?_
  have e := Cardinal.mk_iUnion_le_lift T
  simp only [Cardinal.lift_id,Cardinal.lift_uzero,Cardinal.mk_fintype,Fintype.card_fin,
    Cardinal.lift_natCast] at e
  have b : (⨆ i, #(T i)) ≤ 3 := ciSup_le' bound
  apply e.trans
  refine (mul_le_mul_of_nonneg_left b bot_le).trans ?_
  simp [mul_comm]
#print axioms cmReferenceUnion
end Q484.JointCrystal
