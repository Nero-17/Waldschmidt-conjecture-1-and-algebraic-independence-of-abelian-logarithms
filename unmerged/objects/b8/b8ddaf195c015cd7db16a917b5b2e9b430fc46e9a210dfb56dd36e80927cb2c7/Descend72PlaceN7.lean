import Q484.CrystalFull.Deuring72Residue
namespace Q484.CrystalFull
open IsLocalRing

theorem descend72PlaceN7 {K L : Type*} [Field K] [Field L] [IsAlgClosed K]
    (C : ValuationSubring L) (i : K →+* L) (O : ValuationSubring K)
    (hb : O = C.comap i) (p : ℕ) [Fact p.Prime]
    [CharP (ResidueField C) p] [Algebra (ZMod p) (ResidueField C)]
    [Algebra.IsAlgebraic (ZMod p) (ResidueField C)] :
    ∃ (τ : ResidueField C ≃+* ResidueField O) (t : C →+* ResidueField O),
      t = τ.toRingHom.comp (residue C) ∧ IsLocalHom t ∧
      ∀ a : O, t ⟨i (a : K),(congrArg (fun D : ValuationSubring K => (a : K) ∈ D) hb).mp a.property⟩ =
        residue O a := by
  subst O
  obtain ⟨e,he⟩ := deuring72_residue_equiv C i p
  refine ⟨e.symm,e.symm.toRingHom.comp (residue C),rfl,?_,?_⟩
  · constructor
    intro x hx
    apply (residue_ne_zero_iff_isUnit _).mp
    intro h
    apply hx.ne_zero
    rw [RingHom.comp_apply,h,map_zero]
  · intro a
    change e.symm (residue C (deuring72_inclusion C i a)) = _
    rw [← he,e.symm_apply_apply]

#print axioms descend72PlaceN7
end Q484.CrystalFull
