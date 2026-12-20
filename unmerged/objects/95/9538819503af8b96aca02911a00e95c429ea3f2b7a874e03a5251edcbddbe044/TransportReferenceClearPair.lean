import Q484.CrystalFull.TransportReferenceClearFinite
namespace Q484.Crystal
universe u
variable {M N : Type*} [Field M] [Field N]
theorem transport_reference_clear_pair {O F G : Type u} [CommRing O] [Field F] [Field G]
    [Algebra O M] [Algebra O N] {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* G)
    (s : Finset O) (t : Finset F)
    {x y u w D E B : M} {x' y' u' w' D' E' B' : N} {h : ℕ}
    (a : TransportReferenceCleared O x y u w D E B h)
    (b : TransportReferenceCleared O x' y' u' w' D' E' B' h) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ z ∈ s, z ∈ transportPreimage (j.comp ρ) k) ∧ (∀ z ∈ t, j z ∈ k) ∧
      ∀ A : Subring O, transportPreimage (j.comp ρ) k ≤ A →
      TransportReferenceCleared A x y u w D E B h ∧
      TransportReferenceCleared A x' y' u' w' D' E' B' h := by
  classical
  obtain ⟨l,hl⟩ := transport_reference_clear_finite O _ _ _ _ _ _ _ _ a
  obtain ⟨r,hr⟩ := transport_reference_clear_finite O _ _ _ _ _ _ _ _ b
  obtain ⟨k,fin,onto,inc,ht⟩ := transport_preimage_embedded (p:=p) ρ sur j (s ∪ (l ∪ r)) t
  refine ⟨k,fin,onto,fun z hz => inc z (Finset.mem_union_left _ hz),ht,fun A hA => ?_⟩
  exact ⟨hl A (fun z hz => hA (inc z (Finset.mem_union_right _ (Finset.mem_union_left _ hz)))),
    hr A (fun z hz => hA (inc z (Finset.mem_union_right _ (Finset.mem_union_right _ hz))))⟩
#print axioms transport_reference_clear_pair
end Q484.Crystal
