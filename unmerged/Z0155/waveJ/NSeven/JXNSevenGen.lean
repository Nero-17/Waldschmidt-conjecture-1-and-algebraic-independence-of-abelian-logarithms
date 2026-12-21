import JUNSevenInputs
import JTNSevenGen
import JZNSevenGen
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra
theorem jxIntersectionSections {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B)
    (U V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hv : IsAffineOpen (U ⊓ V)) (hw : IsAffineOpen (f ⁻¹ᵁ (U ⊓ V)))
    {I J : Type} (x : I → Γ(E.total.left, U)) (y : J → Γ(E.total.left, V))
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (l : Γ(E.total.left, U) →ₐ[K] Γ(E.total.left, U ⊓ V))
    (r : Γ(E.total.left, V) →ₐ[K] Γ(E.total.left, U ⊓ V))
    (hm : Function.Surjective (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)))
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    ∃ j : Γ(E.total.left, U ⊓ V) →+* Γ(D.total.left, f ⁻¹ᵁ (U ⊓ V)),
      (f ∣_ (U ⊓ V)) ≫ hv.isoSpec.hom =
        hw.isoSpec.hom ≫ Spec.map (CommRingCat.ofHom j) ∧
      Function.Surjective (MvPolynomial.aeval (R := M)
        (fun a => j (Sum.elim (fun i => l (x i)) (fun k => r (y k)) a))) :=
  juSectionsGen E D (U ⊓ V) (f ⁻¹ᵁ (U ⊓ V)) hv hw
    (Sum.elim (fun i => l (x i)) (fun k => r (y k)))
    (jzRestrictedCoordinates x y hx hy l r hm) f (f ∣_ (U ⊓ V))
    base (jtPreimageSquare f (U ⊓ V))
#print axioms jxIntersectionSections
end Q484.Main
