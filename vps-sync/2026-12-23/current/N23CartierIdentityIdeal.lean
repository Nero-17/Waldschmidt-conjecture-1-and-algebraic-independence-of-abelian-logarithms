import N23DualPrimaryKernel
import N23CartierGroupAlgebra
import N23GeometricIdealDetect
import N23ComponentPointIdempotent
import N23ComponentTranslationRank
import N23HopfPointTranslation
import Q484.CrystalFull.Deuring72Cartier

namespace Q484.CrystalFull
open Module
open scoped Classical
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem n23IdealEqOfColength {k B : Type*} [Field k] [CommRing B]
    [Algebra k B] [FiniteDimensional k B] (J I : Ideal B) (sub : J ≤ I)
    (same : finrank k (B ⧸ (J.restrictScalars k)) = finrank k (B ⧸ (I.restrictScalars k))) :
    J = I := by
  have hj := (J.restrictScalars k).finrank_quotient_add_finrank
  have hi := (I.restrictScalars k).finrank_quotient_add_finrank
  rw [same] at hj
  have eq : J.restrictScalars k = I.restrictScalars k :=
    Submodule.eq_of_le_of_finrank_eq (fun _ hx => sub hx) (Nat.add_left_cancel (hj.trans hi.symm))
  exact Submodule.restrictScalars_injective k B B eq

/-- The component ideal is identified on the original Hopf algebra, including nilpotents. -/
theorem n23CartierIdentityIdeal {k B G : Type*} [Field k] [IsAlgClosed k] [CharP k 2]
    [CommRing B] [HopfAlgebra k B] [FiniteDimensional k B] [CommGroup G]
    (S : Subgroup G) [Finite S] (a d' : ℕ) (odd : Odd d')
    (size : Nat.card S = 2^a * d') (points : Nat.card (B →ₐ[k] k) = 2^a)
    (dim : finrank k B = (2^a)^2) (I : Ideal B)
    (e : (B ⧸ I) ≃ₐ[k] MonoidAlgebra k ↥(n23PowerKernel S (2^a)))
    (kill : I ≤ RingHom.ker (Bialgebra.counitAlgHom k B).toRingHom) :
    let P := Bialgebra.counitAlgHom k B
    ∃ b : B, b * b = b ∧
      (∀ Q : B →ₐ[k] k, Q b = if Q = P then 1 else 0) ∧
      I = Ideal.span ({1 - b} : Set B) ∧
      finrank k (B ⧸ (I.restrictScalars k)) = 2^a ∧
      (∀ Q : B →ₐ[k] k, I ≤ RingHom.ker Q.toRingHom → Q = P) ∧
      n23CartierPoint I e = P := by
  intro P
  let H := n23PowerKernel S (2^a)
  have primary := n23DualPrimaryKernel S a d' odd size
  have expH (x : H) : x ^ (2^a : ℕ) = 1 := by
    apply Subtype.ext
    exact (primary.2.2.1 x.val).mp x.property
  have two : (2 : k) = 0 := by simpa using (CharP.cast_eq_zero k 2)
  obtain ⟨hI,characters⟩ := n23CartierGroupAlgebra (H := ↥H) I e a primary.1
  have aug (Q : B →ₐ[k] k) (hQ : I ≤ RingHom.ker Q.toRingHom) :
      Q = n23CartierPoint I e := by
    obtain ⟨χ,_,test⟩ := characters Q hQ
    exact test.mp (deuring72_character two a expH χ)
  have epsilon : n23CartierPoint I e = P := (aug P kill).symm
  have unique (Q : B →ₐ[k] k) (hQ : I ≤ RingHom.ker Q.toRingHom) : Q = P :=
    (aug Q hQ).trans epsilon
  obtain ⟨b,⟨hb,value⟩,_⟩ := n23ComponentPointIdempotent P
  have idem : IsIdempotentElem b := hb
  have mem : 1 - b ∈ I := by
    obtain ⟨n,hn⟩ := n23GeometricIdealDetect (k := k) I (1 - b) (by
      intro Q hQ
      rw [map_sub,map_one,value Q,if_pos (unique Q hQ),sub_self])
    have hpow : (1 - b) ^ (n+1) ∈ I := by
      rw [pow_succ]
      exact I.mul_mem_right _ hn
    rwa [idem.one_sub.pow_succ_eq n] at hpow
  letI : Finite (B →ₐ[k] k) := Nat.finite_of_card_ne_zero (by rw [points]; positivity)
  letI : Fintype (B →ₐ[k] k) := Fintype.ofFinite _
  have card : Fintype.card (B →ₐ[k] k) = 2^a := by
    rw [← Nat.card_eq_fintype_card,points]
  have rank := n23ComponentTranslationRank P a card dim b idem value (by
    intro Q
    obtain ⟨σ,hσ,_⟩ := Q484.N23.hopfPointTranslation P Q
    exact ⟨σ,hσ⟩)
  have sub : Ideal.span ({1-b} : Set B) ≤ I := I.span_singleton_le_iff_mem.mpr mem
  exact ⟨b,hb,value,(n23IdealEqOfColength (k := k) _ I sub (rank.trans hI.symm)).symm,
    hI,unique,epsilon⟩

#print axioms n23CartierIdentityIdeal
end
end Q484.CrystalFull
