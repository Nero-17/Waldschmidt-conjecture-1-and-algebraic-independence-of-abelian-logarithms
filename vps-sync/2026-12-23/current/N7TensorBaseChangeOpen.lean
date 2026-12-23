import JMapSevenN7TensorBaseChangeOpen

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj TensorProduct
namespace Q484.PackSeven
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 6500000
set_option maxRecDepth 8192
set_option synthInstance.maxSize 4096

theorem n7TensorOpenCoordinates {K : Type} [Field K] (M : Type) [Field M] [Algebra K M]
    (A : AbelianVariety K) {I : Type} [Fintype I]
    (f : A.variety.left ⟶ space I K) [IsClosedImmersion f]
    (hproj : f ≫ projection I K = A.variety.hom) (j : I) :
    let V := f ⁻¹ᵁ U K j
    let hV : IsAffineOpen V := (affine_U K j).preimage f
    let B := Γ(A.variety.left,V)
    let S := M ⊗[K] B
    let d := fun i : I => f.app (U K j) (sectionEquiv K j (ratio K j i))
    let p := pullback.fst (fieldSpecMap K M) A.variety.hom
    let q := pullback.snd (fieldSpecMap K M) A.variety.hom
    let W := q ⁻¹ᵁ V
    let inc : B →ₐ[K] S := Algebra.TensorProduct.includeRight
    (∃! e : Spec (.of S) ≅ W.toScheme,
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) ∧
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec) ∧
    ∀ e : Spec (.of S) ≅ W.toScheme,
      e.hom ≫ W.ι ≫ p = Spec.map (CommRingCat.ofHom (algebraMap M S)) →
      e.hom ≫ W.ι ≫ q = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.fromSpec →
      (e.hom ≫ (q ∣_ V) = Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.isoSpec.inv) ∧
      (∀ b : B, (Scheme.ΓSpecIso (.of S)).hom
        ((e.hom ≫ (q ∣_ V)).appTop (V.topIso.inv b)) = inc b) ∧
      ∀ i, (Scheme.ΓSpecIso (.of S)).hom
        ((e.hom ≫ (q ∣_ V)).appTop (V.topIso.inv (d i))) = (1 : M) ⊗ₜ[K] d i := by
  intro V hV B S d p q W inc
  obtain ⟨e₀,hp₀,hq₀,tensor⟩ := n7TensorBaseChangeOpen M A f hproj j
  constructor
  · refine ⟨e₀,⟨hp₀,hq₀⟩,?_⟩
    rintro e ⟨hp,hq⟩
    apply Iso.ext
    apply (cancel_mono W.ι).mp
    apply pullback.hom_ext
    · rw [Category.assoc,Category.assoc]
      exact hp.trans hp₀.symm
    · rw [Category.assoc,Category.assoc]
      exact hq.trans hq₀.symm
  · intro e _ hq
    have leg : e.hom ≫ (q ∣_ V) =
        Spec.map (CommRingCat.ofHom inc.toRingHom) ≫ hV.isoSpec.inv := by
      apply (cancel_mono V.ι).mp
      rw [Category.assoc,morphismRestrict_ι,Category.assoc]
      exact hq
    have sections : V.topIso.inv ≫ (e.hom ≫ (q ∣_ V)).appTop =
        CommRingCat.ofHom inc.toRingHom ≫ (Scheme.ΓSpecIso (.of S)).inv := by
      rw [leg,Scheme.Hom.comp_appTop,hV.isoSpec_inv_appTop,Category.assoc,
        Iso.inv_hom_id_assoc]
      exact (Scheme.ΓSpecIso_inv_naturality (R := B) (S := CommRingCat.of S)
        (CommRingCat.ofHom inc.toRingHom)).symm
    have coord (b : B) : (Scheme.ΓSpecIso (.of S)).hom
        ((e.hom ≫ (q ∣_ V)).appTop (V.topIso.inv b)) = inc b := by
      have hb : (e.hom ≫ (q ∣_ V)).appTop (V.topIso.inv b) =
          (Scheme.ΓSpecIso (.of S)).inv (inc b) := ConcreteCategory.congr_hom sections b
      rw [hb]
      exact ConcreteCategory.congr_hom (Scheme.ΓSpecIso (.of S)).inv_hom_id (inc b)
    exact ⟨leg,coord,fun i => (coord (d i)).trans (tensor i)⟩

#print axioms n7TensorOpenCoordinates
end Q484.PackSeven
