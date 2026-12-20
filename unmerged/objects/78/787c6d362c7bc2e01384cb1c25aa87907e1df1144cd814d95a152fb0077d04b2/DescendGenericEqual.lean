import Mathlib
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.HeightFull

theorem descendGenericEqual {R K : Type} [CommRing R] [Field K]
    (ρ : R →+* K) (hρ : Function.Injective ρ)
    {X Y : Over (Spec (.of R))} [Flat X.hom] [LocallyOfFinitePresentation X.hom]
    [AlgebraicGeometry.IsReduced X.left] [IsSeparated Y.hom] (a b : X ⟶ Y)
    (he : pullback.fst X.hom (Spec.map (CommRingCat.ofHom ρ)) ≫ a.left =
      pullback.fst X.hom (Spec.map (CommRingCat.ofHom ρ)) ≫ b.left) : a = b := by
  let p := Spec.map (CommRingCat.ofHom ρ)
  have hd : Dense (Set.range p) := by
    change DenseRange (PrimeSpectrum.comap ρ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot ρ).mp hρ]
    exact bot_le
  have : IsDominant (pullback.fst X.hom p) := by
    constructor
    apply dense_iff_inter_open.mpr
    intro U hu hn
    obtain ⟨_,⟨x,hx,rfl⟩,z,hz⟩ := dense_iff_inter_open.mp hd _ (X.hom.isOpenMap U hu)
      (hn.image X.hom)
    obtain ⟨w,hw,_⟩ := Scheme.Pullback.exists_preimage_pullback (f:=X.hom) (g:=p) x z hz.symm
    exact ⟨x,hx,w,hw⟩
  apply Over.OverMorphism.ext
  exact ext_of_isDominant_of_isSeparated Y.hom ((Over.w a).trans (Over.w b).symm)
    (pullback.fst X.hom p) he

#print axioms descendGenericEqual
end Q484.HeightFull
