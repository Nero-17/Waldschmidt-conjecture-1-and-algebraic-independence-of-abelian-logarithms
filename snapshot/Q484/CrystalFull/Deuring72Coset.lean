import Q484.CrystalFull.Deuring72BranchAction

namespace Q484.CrystalFull
open IsLocalRing
open scoped TensorProduct
universe u

theorem deuring72_detect_idempotent {A : Type u} [CommRing A] {a : A}
    (ha : IsIdempotentElem a)
    (points : ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : A →+* L), p a = 1) :
    a = 1 := by
  by_contra h
  have proper : Ideal.span ({a} : Set A) ≠ ⊤ := by
    intro eq
    have hu := Ideal.span_singleton_eq_top.mp eq
    exact h (hu.mul_right_inj.mp (show a * a = a * 1 by rw [ha.eq, mul_one]))
  obtain ⟨m,hm,hle⟩ := Ideal.exists_le_maximal _ proper
  letI : m.IsMaximal := hm
  letI := Ideal.Quotient.field m
  have hz : Ideal.Quotient.mk m a = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (hle (Ideal.subset_span (Set.mem_singleton _)))
  have eq := points (AlgebraicClosure (A ⧸ m))
    ((algebraMap (A ⧸ m) (AlgebraicClosure (A ⧸ m))).comp (Ideal.Quotient.mk m))
  rw [RingHom.comp_apply,hz,map_zero] at eq
  exact zero_ne_one eq

theorem deuring72_coset_difference
    {B R S : Type u} [CommRing B] [IsLocalRing B] [CommRing R] [CommRing S]
    [Algebra B R] [Algebra B S]
    (e : S) (he : IsIdempotentElem e)
    (diff : S →ₐ[B] R ⊗[B] R)
    (same : ∀ (L : Type u) [Field L] [IsAlgClosed L] (p : R ⊗[B] R →+* L),
      (∀ z ∈ maximalIdeal B, p (algebraMap B (R ⊗[B] R) z) = 0) → p (diff e) = 1) :
    Ideal.Quotient.mk ((maximalIdeal B).map (algebraMap B (R ⊗[B] R))) (diff e) = 1 := by
  let I := (maximalIdeal B).map (algebraMap B (R ⊗[B] R))
  apply deuring72_detect_idempotent
  · change Ideal.Quotient.mk I (diff e) * Ideal.Quotient.mk I (diff e) =
      Ideal.Quotient.mk I (diff e)
    rw [← map_mul, ← map_mul, he.eq]
  intro L _ _ p
  apply same L (p.comp (Ideal.Quotient.mk I))
  intro z hz
  rw [RingHom.comp_apply, Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_map_of_mem _ hz),
    map_zero]

#print axioms deuring72_coset_difference
end Q484.CrystalFull
