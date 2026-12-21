import JXNSevenGen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra

theorem jaaAffineIntersection {X S : Scheme} [IsAffine S] (f : X ⟶ S)
    [IsSeparated f] {U V : X.Opens} (hu : IsAffineOpen U) (hv : IsAffineOpen V) :
    IsAffineOpen (U ⊓ V) :=
  (isAffineHom_diagonal_iff (f := f)).mp (by infer_instance) ⊤ (isAffineOpen_top _)
    U (by simp) V (by simp) hu hv

theorem jaaSurj {R T : CommRingCat} (g : R ⟶ T)
    [IsClosedImmersion (Spec.map g)] : Function.Surjective g := by
  have h := (IsClosedImmersion.isAffine_surjective_of_isAffine (Spec.map g)).2
  have hs := (ConcreteCategory.bijective_of_isIso (Scheme.ΓSpecIso T).hom).2.comp h
  intro t
  obtain ⟨s, hs⟩ := hs t
  refine ⟨(Scheme.ΓSpecIso R).hom s, ?_⟩
  change ((Scheme.ΓSpecIso R).hom ≫ g) s = t
  rw [← Scheme.ΓSpecIso_naturality]
  exact hs

theorem jaaIntersectionSections {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B) [IsSeparated E.total.hom]
    (U V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    {ι κ : Type} (x : ι → Γ(E.total.left, U)) (y : κ → Γ(E.total.left, V))
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (l : Γ(E.total.left, U) →ₐ[K] Γ(E.total.left, U ⊓ V))
    (r : Γ(E.total.left, V) →ₐ[K] Γ(E.total.left, U ⊓ V))
    [IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom))]
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    ∃ j : Γ(E.total.left, U ⊓ V) →+* Γ(D.total.left, f ⁻¹ᵁ (U ⊓ V)),
      Function.Surjective (MvPolynomial.aeval (R := M)
        (fun a => j (Sum.elim (fun i => l (x i)) (fun k => r (y k)) a))) := by
  have hi := jaaAffineIntersection E.total.hom hu hv
  haveI : IsAffineHom f := MorphismProperty.of_isPullback base.flip
    (show IsAffineHom (Spec.map (CommRingCat.ofHom (algebraMap K M))) by infer_instance)
  have hm := jaaSurj (CommRingCat.ofHom
    (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom)
  obtain ⟨j, _, h⟩ := jxIntersectionSections E D U V f hi (hi.preimage f)
    x y hx hy l r hm base
  exact ⟨j, h⟩

#print axioms jaaIntersectionSections
end Q484.Main
