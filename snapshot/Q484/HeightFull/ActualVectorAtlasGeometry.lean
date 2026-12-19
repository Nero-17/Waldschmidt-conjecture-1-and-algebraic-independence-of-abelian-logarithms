import Q484.HeightFull.ActualVectorAtlasCubic

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.AffineSpace
open Q484.Geometry
namespace Q484.HeightFull.ActualVectorAtlas
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

private theorem affineLineProperty (P : MorphismProperty Scheme.{0})
    [P.RespectsIso] [IsZariskiLocalAtTarget P]
    {X S : Scheme.{0}} {π : X ⟶ S} {U V : S.Opens}
    {i : 𝔸(Unit; U.toScheme) ⟶ X} {j : 𝔸(Unit; V.toScheme) ⟶ X}
    (cover : U ⊔ V = ⊤)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π)
    (line : ∀ T : Scheme.{0}, P (𝔸(Unit; T) ↘ T)) : P π := by
  have chart (W : S.Opens) (k : 𝔸(Unit; W.toScheme) ⟶ X)
      (h : IsPullback (𝔸(Unit; W.toScheme) ↘ W.toScheme) k W.ι π) :
      P (π ∣_ W) := by
    let e := h.isoPullback ≪≫ (isPullback_morphismRestrict π W).isoPullback.symm
    have he : e.hom ≫ (π ∣_ W) = (𝔸(Unit; W.toScheme) ↘ W.toScheme) := by
      unfold e
      rw [Iso.trans_hom, Iso.symm_hom, Category.assoc,
        (isPullback_morphismRestrict π W).isoPullback_inv_fst]
      exact h.isoPullback_hom_fst
    rw [← MorphismProperty.cancel_left_of_respectsIso (P := P) e.hom, he]
    exact line _
  apply IsZariskiLocalAtTarget.of_forall_exists_morphismRestrict (P := P)
  intro y
  have hy : y ∈ U ⊔ V := by rw [cover]; exact Set.mem_univ _
  rcases (show y ∈ U ∨ y ∈ V from hy) with h | h
  · exact ⟨U,h,chart U i hi⟩
  · exact ⟨V,h,chart V j hj⟩

theorem geometry {K : Type} [Field K] (A : AbelianVariety K)
    {X : Scheme.{0}} {π : X ⟶ A.variety.left} {U V : A.variety.left.Opens}
    {i : 𝔸(Unit; U.toScheme) ⟶ X} {j : 𝔸(Unit; V.toScheme) ⟶ X}
    (cover : U ⊔ V = ⊤)
    (hi : IsPullback (𝔸(Unit; U.toScheme) ↘ U.toScheme) i U.ι π)
    (hj : IsPullback (𝔸(Unit; V.toScheme) ↘ V.toScheme) j V.ι π) :
    Smooth π ∧ Surjective π ∧ LocallyOfFiniteType π ∧ QuasiCompact π ∧ IsSeparated π ∧
    LocallyOfFiniteType (π ≫ A.variety.hom) ∧ QuasiCompact (π ≫ A.variety.hom) ∧
    IsSeparated (π ≫ A.variety.hom) := by
  have sm : Smooth π := affineLineProperty (@Smooth) cover hi hj (fun _ => inferInstance)
  have onto : Surjective π := affineLineProperty (@Surjective) cover hi hj (fun _ => inferInstance)
  have qc : QuasiCompact π := affineLineProperty (@QuasiCompact) cover hi hj (fun _ => inferInstance)
  have sep : IsSeparated π := affineLineProperty (@IsSeparated) cover hi hj (fun _ => inferInstance)
  exact ⟨sm,onto,inferInstance,qc,sep,inferInstance,inferInstance,inferInstance⟩

#print axioms geometry
end Q484.HeightFull.ActualVectorAtlas
