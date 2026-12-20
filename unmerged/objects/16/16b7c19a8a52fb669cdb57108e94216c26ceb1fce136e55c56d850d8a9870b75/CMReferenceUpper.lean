import Mathlib

namespace Q484.JointCrystal
open Cardinal
variable {k K : Type} [Field k] [Field K] [Algebra k K] (F : IntermediateField k K)

theorem cmReferenceUpper (S : Finset K)
    (h : F ≤ IntermediateField.adjoin k (S : Set K)) :
    Algebra.trdeg k F ≤ (S.card : Cardinal) := by
  let D := IntermediateField.adjoin k (S : Set K)
  let y : ↥S → D := fun x => ⟨x, IntermediateField.subset_adjoin k (S : Set K) x.property⟩
  have he : (IntermediateField.adjoin k (Set.range y)).map D.val = D := by
    rw [IntermediateField.adjoin_map, ← Set.range_comp]
    change IntermediateField.adjoin k (Set.range (Subtype.val : ↥S → K)) = D
    rw [Subtype.range_coe]
  let _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.range y)) D := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : (a : K) ∈ (IntermediateField.adjoin k (Set.range y)).map D.val :=
      by rw [he]; exact a.property
    obtain ⟨b, hb, hba⟩ := ha
    have hba' : b = a := D.val.injective hba
    subst b
    exact isAlgebraic_algebraMap (⟨a, hb⟩ : IntermediateField.adjoin k (Set.range y))
  have hd : Algebra.trdeg k D ≤ (S.card : Cardinal) := by
    refine (Algebra.IsAlgebraic.trdeg_le_cardinalMk k (Set.range y)).trans ?_
    simpa using (show #(Set.range y) ≤ #↥S from Cardinal.mk_range_le)
  let _ : Algebra.IsAlgebraic (Algebra.adjoin k (Set.univ : Set F)) F := by
    apply IntermediateField.isAlgebraic_adjoin_iff_top.mp
    constructor
    intro a
    have ha : a ∈ IntermediateField.adjoin k (Set.univ : Set F) :=
      IntermediateField.subset_adjoin k _ (Set.mem_univ _)
    exact isAlgebraic_algebraMap (⟨a, ha⟩ : IntermediateField.adjoin k (Set.univ : Set F))
  obtain ⟨t, ht, hb⟩ := exists_isTranscendenceBasis_subset (R := k) (Set.univ : Set F)
  let f : F →ₐ[k] D := IntermediateField.inclusion h
  have hi := hb.1.map' (f := f) f.injective
  rw [← hb.cardinalMk_eq_trdeg]
  simpa using hi.lift_cardinalMk_le_trdeg.trans (Cardinal.lift_le.mpr hd)

open scoped Classical
theorem cmReferenceUpperTwo (u v : K) (h : F ≤ IntermediateField.adjoin k {u,v}) :
    Algebra.trdeg k F ≤ 2 := by
  refine (cmReferenceUpper F {u,v} (by simpa using h)).trans ?_
  have hc : ({u,v} : Finset K).card ≤ 2 := by
    simpa using Finset.card_insert_le u ({v} : Finset K)
  exact_mod_cast hc

theorem cmReferenceUpperThree (u v w : K) (h : F ≤ IntermediateField.adjoin k {u,v,w}) :
    Algebra.trdeg k F ≤ 3 := by
  refine (cmReferenceUpper F {u,v,w} (by simpa using h)).trans ?_
  have hc : ({u,v,w} : Finset K).card ≤ 3 := by
    have h₂ := Finset.card_insert_le v ({w} : Finset K)
    have h₃ := Finset.card_insert_le u ({v,w} : Finset K)
    rw [Finset.card_singleton] at h₂
    omega
  exact_mod_cast hc

end Q484.JointCrystal
