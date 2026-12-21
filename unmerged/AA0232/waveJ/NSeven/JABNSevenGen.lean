import JAANSevenGen
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct
namespace Q484.Main

theorem jabOpenProduct {X S : Scheme} (p : X ⟶ S) [IsSeparated p]
    (U V : X.Opens) {P : Scheme} (a : P ⟶ U.toScheme) (b : P ⟶ V.toScheme)
    (sq : IsPullback a b (U.ι ≫ p) (V.ι ≫ p))
    (d : (U ⊓ V).toScheme ⟶ P)
    (ha : d ≫ a = X.homOfLE inf_le_left)
    (hb : d ≫ b = X.homOfLE inf_le_right) : IsClosedImmersion d := by
  have h : d ≫ sq.isoPullback.hom =
      (isPullback_opens_inf U V).isoPullback.hom ≫ pullback.mapDesc U.ι V.ι p := by
    apply pullback.hom_ext
    · simp [ha]
    · simp [hb]
  rw [← MorphismProperty.cancel_right_of_respectsIso @IsClosedImmersion _
    sq.isoPullback.hom, h]
  infer_instance

theorem jabTensorClosed {K A B C : Type} [Field K] [CommRing A] [CommRing B]
    [CommRing C] [Algebra K A] [Algebra K B] [Algebra K C]
    (l : A →ₐ[K] C) (r : B →ₐ[K] C)
    {X : Scheme} (p : X ⟶ Spec (CommRingCat.of K)) [IsSeparated p]
    (U V : X.Opens)
    (u : U.toScheme ≅ Spec (CommRingCat.of A))
    (v : V.toScheme ≅ Spec (CommRingCat.of B))
    (w : (U ⊓ V).toScheme ≅ Spec (CommRingCat.of C))
    (hu : U.ι ≫ p = u.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K A)))
    (hv : V.ι ≫ p = v.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap K B)))
    (hl : X.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ u.hom =
      w.hom ≫ Spec.map (CommRingCat.ofHom l.toRingHom))
    (hr : X.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ v.hom =
      w.hom ≫ Spec.map (CommRingCat.ofHom r.toRingHom)) :
    IsClosedImmersion (Spec.map (CommRingCat.ofHom
      (Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)).toRingHom)) := by
  let m := Algebra.TensorProduct.lift l r (fun _ _ => Commute.all _ _)
  let i := pullbackSpecIso K A B
  let a := i.inv ≫ pullback.fst _ _ ≫ u.inv
  let b := i.inv ≫ pullback.snd _ _ ≫ v.inv
  have sq : IsPullback a b (U.ι ≫ p) (V.ι ≫ p) := by
    refine (IsPullback.of_hasPullback
      (Spec.map (CommRingCat.ofHom (algebraMap K A)))
      (Spec.map (CommRingCat.ofHom (algebraMap K B)))).of_iso
      i u.symm v.symm (Iso.refl _) ?_ ?_ ?_ ?_
    all_goals simp [a, b, hu, hv]
  rw [← MorphismProperty.cancel_left_of_respectsIso @IsClosedImmersion w.hom]
  apply jabOpenProduct p U V a b sq
  · apply (cancel_mono u.hom).mp
    simp only [a, i, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      pullbackSpecIso_inv_fst, hl, ← Spec.map_comp]
    congr 2
    ext x
    change m (x ⊗ₜ[K] (1 : B)) = l x
    simp [m]
  · apply (cancel_mono v.hom).mp
    simp only [b, i, Category.assoc, Iso.inv_hom_id, Category.comp_id,
      pullbackSpecIso_inv_snd, hr, ← Spec.map_comp]
    congr 2
    ext x
    change m ((1 : A) ⊗ₜ[K] x) = r x
    simp [m]

#print axioms jabTensorClosed
end Q484.Main
open Q484.Geometry Q484.Local
open scoped CategoryTheory.MonObj
namespace Q484.Main
attribute [local instance] sectionAlgebra
theorem jabIntersectionSections {K M : Type} [Field K] [Field M] [Algebra K M]
    {A : AbelianVariety K} {B : AbelianVariety M}
    (E : VectorExtension A) (D : VectorExtension B) [IsSeparated E.total.hom]
    (U V : E.total.left.Opens) (f : D.total.left ⟶ E.total.left)
    (hu : IsAffineOpen U) (hv : IsAffineOpen V)
    {I J : Type} (x : I → Γ(E.total.left, U)) (y : J → Γ(E.total.left, V))
    (hx : Function.Surjective (MvPolynomial.aeval (R := K) x))
    (hy : Function.Surjective (MvPolynomial.aeval (R := K) y))
    (l : Γ(E.total.left, U) →ₐ[K] Γ(E.total.left, U ⊓ V))
    (r : Γ(E.total.left, V) →ₐ[K] Γ(E.total.left, U ⊓ V))
    (hl : E.total.left.homOfLE (show U ⊓ V ≤ U from inf_le_left) ≫ hu.isoSpec.hom =
      (jaaAffineIntersection E.total.hom hu hv).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom l.toRingHom))
    (hr : E.total.left.homOfLE (show U ⊓ V ≤ V from inf_le_right) ≫ hv.isoSpec.hom =
      (jaaAffineIntersection E.total.hom hu hv).isoSpec.hom ≫ Spec.map (CommRingCat.ofHom r.toRingHom))
    (base : IsPullback f D.total.hom E.total.hom
      (Spec.map (CommRingCat.ofHom (algebraMap K M)))) :
    ∃ j : Γ(E.total.left, U ⊓ V) →+* Γ(D.total.left, f ⁻¹ᵁ (U ⊓ V)),
      Function.Surjective (MvPolynomial.aeval (R := M)
        (fun a => j (Sum.elim (fun i => l (x i)) (fun k => r (y k)) a))) := by
  haveI := jabTensorClosed l r E.total.hom U V hu.isoSpec hv.isoSpec
    (jaaAffineIntersection E.total.hom hu hv).isoSpec
    (juStructureMap E U hu) (juStructureMap E V hv) hl hr
  exact jaaIntersectionSections E D U V f hu hv x y hx hy l r base
#print axioms jabIntersectionSections
end Q484.Main
