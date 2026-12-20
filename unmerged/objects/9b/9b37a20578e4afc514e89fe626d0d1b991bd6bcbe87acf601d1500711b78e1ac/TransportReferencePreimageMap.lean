import Q484.CrystalFull.TransportReferencePreimage
namespace Q484.Crystal
universe u
variable {O F G : Type u} [CommRing O] [Field F] [Field G]
theorem transport_preimage_embedded {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (j : F →+* G)
    (s : Finset O) (t : Finset F) :
    ∃ k : Subfield G, Finite k ∧ Function.Surjective (transportPreimageMap (j.comp ρ) k) ∧
      (∀ x ∈ s, x ∈ transportPreimage (j.comp ρ) k) ∧ (∀ z ∈ t, j z ∈ k) := by
  obtain ⟨M,fin,_,hs,ht⟩ := transport_preimage_finite (p:=p) ρ sur s t
  let f : M → M.map j := fun z => ⟨j z, z.val,z.property,rfl⟩
  have onto : Function.Surjective f := by
    rintro ⟨y,x,hx,rfl⟩
    exact ⟨⟨x,hx⟩,rfl⟩
  refine ⟨M.map j,Finite.of_surjective f onto,transport_preimage_surjective _ _ ?_,?_,?_⟩
  · rintro _ ⟨x,hx,rfl⟩
    obtain ⟨y,rfl⟩ := sur x
    exact ⟨y,rfl⟩
  · exact fun x hx => show j (ρ x) ∈ M.map j from ⟨ρ x,hs x hx,rfl⟩
  · exact fun z hz => ⟨z,ht z hz,rfl⟩

theorem transport_preimage_unit (ρ : O →+* F) (k : Subfield F)
    (x : transportPreimage ρ k) (hx : IsUnit (x.val : O)) : IsUnit x := by
  obtain ⟨y,hy⟩ := isUnit_iff_exists_inv.mp hx
  have eq : ρ x.val * ρ y = 1 := by rw [← map_mul,hy,map_one]
  have mem : ρ y ∈ k := by
    have hx' : ρ x.val ∈ k := x.property
    rw [← inv_eq_of_mul_eq_one_right eq]
    exact k.inv_mem hx'
  exact isUnit_iff_exists_inv.mpr ⟨⟨y,mem⟩,Subtype.ext hy⟩
#print axioms transport_preimage_embedded
#print axioms transport_preimage_unit
end Q484.Crystal
