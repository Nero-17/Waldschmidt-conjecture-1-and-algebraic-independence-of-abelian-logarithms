import JABNSevenGen
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra

noncomputable def jahRestriction {K : Type} [Field K] {A : AbelianVariety K}
    (E : VectorExtension A) {W U : E.total.left.Opens} (h : W ≤ U) :
    Γ(E.total.left, U) →ₐ[K] Γ(E.total.left, W) :=
  { (E.total.left.presheaf.map (homOfLE h).op).hom with
    commutes' := by
      intro c
      have hcomp : E.total.left.presheaf.map (homOfLE (show U ≤ ⊤ from le_top)).op ≫
          E.total.left.presheaf.map (homOfLE h).op =
          E.total.left.presheaf.map (homOfLE (show W ≤ ⊤ from le_top)).op := by
        rw [← E.total.left.presheaf.map_comp] <;> rfl
      exact congrArg (fun g : Γ(E.total.left, ⊤) ⟶ Γ(E.total.left, W) =>
        g (E.total.hom.appTop ((Scheme.ΓSpecIso (CommRingCat.of K)).inv c))) hcomp }

theorem jahIntersectionSections {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B) [IsSeparated E.total.hom]
    (U V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    {I J : Type} (x : I → Γ(E.total.left, U)) (y : J → Γ(E.total.left, V))
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    ∃ j : Γ(E.total.left, U ⊓ V) →+* Γ(D.total.left, f ⁻¹ᵁ (U ⊓ V)),
      Function.Surjective (MvPolynomial.aeval (R := M)
        (fun a => j (Sum.elim
          (fun i => E.total.left.presheaf.map (homOfLE (show U ⊓ V ≤ U from inf_le_left)).op (x i))
          (fun k => E.total.left.presheaf.map (homOfLE (show U ⊓ V ≤ V from inf_le_right)).op (y k)) a))) := by
  refine jabIntersectionSections E D U V f hu hv x y hx hy
    (jahRestriction E (show U ⊓ V ≤ U from inf_le_left))
    (jahRestriction E (show U ⊓ V ≤ V from inf_le_right)) ?_ ?_ base
  · rw [hu.isoSpec_hom, (jaaAffineIntersection E.total.hom hu hv).isoSpec_hom]
    exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U ⊓ V) U inf_le_left).symm
  · rw [hv.isoSpec_hom, (jaaAffineIntersection E.total.hom hu hv).isoSpec_hom]
    exact (Scheme.Opens.toSpecΓ_SpecMap_presheaf_map (U ⊓ V) V inf_le_right).symm

#print axioms jahIntersectionSections
end Q484.Main
