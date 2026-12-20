import Q484.CrystalFull.LiftFiniteDefinition
namespace Q484.Crystal
universe u
variable {O F : Type u} [CommRing O] [Field F]
def transportPreimage (ρ : O →+* F) (k : Subfield F) : Subring O :=
  k.toSubring.comap ρ
def transportPreimageMap (ρ : O →+* F) (k : Subfield F) : transportPreimage ρ k →+* k :=
  (ρ.comp (transportPreimage ρ k).subtype).codRestrict k.toSubring fun x => x.property
theorem transport_preimage_map (ρ : O →+* F) (k : Subfield F)
    (x : transportPreimage ρ k) :
    k.subtype (transportPreimageMap ρ k x) = ρ ((transportPreimage ρ k).subtype x) := rfl
theorem transport_preimage_surjective (ρ : O →+* F) (k : Subfield F)
    (sur : ∀ z ∈ k, ∃ x, ρ x = z) :
    Function.Surjective (transportPreimageMap ρ k) := by
  intro z
  obtain ⟨x,h⟩ := sur z z.property
  exact ⟨⟨x,show ρ x ∈ k from h.symm ▸ z.property⟩,Subtype.ext h⟩
theorem transport_preimage_finite {p : ℕ} [Fact p.Prime]
    [Algebra (ZMod p) F] [Algebra.IsAlgebraic (ZMod p) F]
    (ρ : O →+* F) (sur : Function.Surjective ρ) (s : Finset O) (t : Finset F) :
    ∃ k : Subfield F, Finite k ∧ Function.Surjective (transportPreimageMap ρ k) ∧
      (∀ x ∈ s, x ∈ transportPreimage ρ k) ∧ (∀ z ∈ t, z ∈ k) := by
  classical
  let M := IntermediateField.adjoin (ZMod p) (↑(s.image ρ ∪ t) : Set F)
  have dim : FiniteDimensional (ZMod p) M := by
    apply IntermediateField.finiteDimensional_adjoin
    intro x _
    exact (Algebra.IsAlgebraic.isAlgebraic (R:=ZMod p) x).isIntegral
  refine ⟨M.toSubfield,show Finite M from Module.finite_of_finite (ZMod p),
    transport_preimage_surjective ρ M.toSubfield (fun z _ => sur z),?_,?_⟩
  · intro x hx
    change ρ x ∈ M
    exact IntermediateField.subset_adjoin (Finset.mem_union_left _ (Finset.mem_image_of_mem ρ hx))
  · intro x hx
    change x ∈ M
    exact IntermediateField.subset_adjoin (Finset.mem_union_right _ hx)
#print axioms transport_preimage_finite
end Q484.Crystal
