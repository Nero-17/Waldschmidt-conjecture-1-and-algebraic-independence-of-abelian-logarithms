import Q484.HeightFull.ModelMultiply

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open Q484.Geometry

variable {O Ω : Type} [CommRing O] [IsDomain O] [Field Ω]
    (Y : Over (Spec (.of O))) [GrpObj Y] [IsSeparated Y.hom]

theorem separated_model_injective (ρ : O →+* Ω) (hρ : Function.Injective ρ) :
    Function.Injective (restrictPoints Y (modelArrow ρ)) := by
  have : IsDominant (Spec.map (CommRingCat.ofHom ρ)) := by
    constructor
    change DenseRange (PrimeSpectrum.comap ρ)
    rw [PrimeSpectrum.denseRange_comap_iff_ker_le_nilRadical,
      (RingHom.injective_iff_ker_eq_bot ρ).mp hρ]
    exact bot_le
  intro x y h
  apply Additive.toMul.injective
  apply Over.OverMorphism.ext
  apply ext_of_isDominant_of_isSeparated (X := Spec (.of O)) Y.hom
    ((Over.w x.toMul).trans (Over.w y.toMul).symm) (Spec.map (CommRingCat.ofHom ρ))
  have he : modelArrow ρ ≫ x.toMul = modelArrow ρ ≫ y.toMul := congrArg Additive.toMul h
  exact congrArg (fun z => z.left) he

end Q484.Height

