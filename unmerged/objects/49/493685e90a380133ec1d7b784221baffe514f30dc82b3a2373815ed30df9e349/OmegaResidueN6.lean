import Mathlib.AlgebraicGeometry.ResidueField
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry

theorem omegaResidue {X : Scheme} (z : X) (g : X ⟶ X) (hz : g z = z) :
    ∃ φ : X.residueField z →+* X.residueField z,
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecResidueField z =
        X.fromSpecResidueField z ≫ g := by
  refine ⟨((X.residueFieldCongr hz.symm).hom ≫ g.residueFieldMap z).hom, ?_⟩
  change Spec.map ((X.residueFieldCongr hz.symm).hom ≫ g.residueFieldMap z) ≫
    X.fromSpecResidueField z = _
  rw [Spec.map_comp, Category.assoc, Scheme.residueFieldCongr_fromSpecResidueField,
    Scheme.Hom.SpecMap_residueFieldMap_fromSpecResidueField]

#print axioms omegaResidue
end Q484.Unnumbered
namespace Q484.Unnumbered
open CategoryTheory AlgebraicGeometry
theorem omegaStalk {X : Scheme} (z : X) (g : X ⟶ X) (hz : g z = z) :
    ∃ φ : X.presheaf.stalk z →+* X.presheaf.stalk z,
      Spec.map (CommRingCat.ofHom φ) ≫ X.fromSpecStalk z =
        X.fromSpecStalk z ≫ g := by
  refine ⟨(X.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ g.stalkMap z).hom, ?_⟩
  change Spec.map (X.presheaf.stalkSpecializes (specializes_of_eq hz) ≫ g.stalkMap z) ≫
    X.fromSpecStalk z = _
  rw [Spec.map_comp, Category.assoc, Scheme.SpecMap_stalkSpecializes_fromSpecStalk,
    Scheme.SpecMap_stalkMap_fromSpecStalk]
#print axioms omegaStalk
end Q484.Unnumbered
