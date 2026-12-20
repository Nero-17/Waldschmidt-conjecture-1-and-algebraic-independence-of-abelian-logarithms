import Q484.HeightFull.TorusGeneric
import Q484.HeightFull.SeparatedModel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height

open Q484.Geometry Q484.Readout IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

variable {K H O Ω J : Type} [Field K] [Field H] [Algebra K H] [CommRing O] [Algebra O H]
  [Field Ω] [Algebra K Ω] [Algebra H Ω] [IsScalarTower K H Ω]
  {G : Over (Spec (.of K))} [GrpObj G] {X : Over (Spec (.of O))} [GrpObj X]
  (e : (Over.pullback (fieldSpecMap K H)).obj G ≅
    (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).obj X) [IsMonHom e.hom]

private theorem modelGenericMap_toric_function (a : schemeTorus K J ⟶ G) (b : schemeTorus O J ⟶ X)
    (comm : torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map a ≫ e.hom =
      torusLift O H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map b)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (hi : ∀ z, (i z).toMul = unitPoint K Ω J z ≫ a)
    (torusO : (J → Additive Oˣ) → integralPoints X)
    (tor : ∀ z, (torusO z).toMul = unitSections O J z ≫ b)
    (z : J → Additive Oˣ) :
    towerPoints K H Ω G (modelGenericMap G X e (torusO z)) =
      i (fun j => Additive.ofMul
        (Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom (z j).toMul)) := by
  let _ : Algebra O Ω := ((algebraMap H Ω).comp (algebraMap O H)).toAlgebra
  have : IsScalarTower O H Ω := IsScalarTower.of_algebraMap_eq (fun _ => rfl)
  let w := fun j => Additive.ofMul (Units.map (algebraMap O Ω).toMonoidHom (z j).toMul)
  have hu : fieldSpecMap H Ω ≫ fieldSpecMap K H = fieldSpecMap K Ω := Over.w (towerArrow K H Ω)
  have hv : fieldSpecMap H Ω ≫ Spec.map (CommRingCat.ofHom (algebraMap O H)) =
      Spec.map (CommRingCat.ofHom (algebraMap O Ω)) :=
    (Spec.map_comp (CommRingCat.ofHom (algebraMap O H)) (CommRingCat.ofHom (algebraMap H Ω))).symm
  apply (geometricCompare G X e Ω).injective
  rw [modelGenericMap_extension]
  have h : restrictPoints X (modelArrow ((algebraMap H Ω).comp (algebraMap O H))) (torusO z) =
      Additive.ofMul (unitPoint O Ω J w ≫ b) := by
    apply Additive.toMul.injective
    apply Over.OverMorphism.ext
    change Spec.map (CommRingCat.ofHom (algebraMap O Ω)) ≫ (torusO z).toMul.left = _
    rw [tor, Over.comp_left, ← Category.assoc, unitSections_change]
    rfl
  rw [h]
  change _ = genericCompare G X _ _ e _ _ _ hu hv (i w)
  have hi' : i w = Additive.ofMul (unitPoint K Ω J w ≫ a) :=
    Additive.toMul.injective (hi w)
  rw [hi']
  apply (pullPoints X _ _ _ hv).injective
  simp only [genericCompare, AddEquiv.trans_apply, AddEquiv.apply_symm_apply]
  apply Additive.toMul.injective
  change _ = (pullPoints G _ _ _ hu (Additive.ofMul (unitPoint K Ω J w ≫ a))).toMul ≫ e.hom
  rw [pullPoints_unit b hv, pullPoints_unit a hu, Category.assoc, Category.assoc, comm]


private theorem lift_additive {A B J : Type} [AddGroup A] [AddGroup B]
    {M N : Type} [CommGroup M] [CommGroup N] (t : (J → Additive M) → A)
    (k : A →+ B) (hk : Function.Injective k) (i : (J → Additive N) →+ B) (u : M →* N)
    (ht : ∀ z, k (t z) = i (fun j => Additive.ofMul (u (z j).toMul))) :
    ∃ a : (J → Additive M) →+ A, ∀ z, a z = t z := by
  refine ⟨⟨⟨t, hk ?_⟩, fun x y => hk ?_⟩, fun _ => rfl⟩
  · change k (t 0) = k 0
    rw [ht, map_zero]
    refine (congrArg i ?_).trans i.map_zero
    funext j
    exact congrArg Additive.ofMul (u.map_one)
  · change k (t (x + y)) = k (t x + t y)
    rw [ht, map_add, ht, ht, ← map_add]
    apply congrArg i
    funext j
    exact congrArg Additive.ofMul (u.map_mul (x j).toMul (y j).toMul)

set_option backward.isDefEq.respectTransparency true in
theorem goodOpenTorusAdd [IsDomain O] [IsFractionRing O H] [IsSeparated X.hom]
    (a : schemeTorus K J ⟶ G) (b : schemeTorus O J ⟶ X)
    (comm : torusLift K H J ≫ (Over.pullback (fieldSpecMap K H)).map a ≫ e.hom =
      torusLift O H J ≫ (Over.pullback (Spec.map (CommRingCat.ofHom (algebraMap O H)))).map b)
    (i : (J → Additive Ωˣ) →+ fieldRows G Ω)
    (hi : ∀ z, (i z).toMul = unitPoint K Ω J z ≫ a) :
    ∃ torusO : (J → Additive Oˣ) →+ integralPoints X,
      ∀ z, (torusO z).toMul = unitSections O J z ≫ b := by
  let t := fun z : J → Additive Oˣ => (Additive.ofMul (unitSections O J z ≫ b) : integralPoints X)
  let k : integralPoints X →+ fieldRows G Ω := (towerPoints K H Ω G).comp (modelGenericMap G X e)
  have hk : Function.Injective k := by
    intro x y h
    apply separated_model_injective X ((algebraMap H Ω).comp (algebraMap O H))
      ((algebraMap H Ω).injective.comp (IsFractionRing.injective O H))
    rw [← modelGenericMap_extension G X e Ω, ← modelGenericMap_extension G X e Ω]
    exact congrArg (geometricCompare G X e Ω) h

  let u : Oˣ →* Ωˣ := Units.map ((algebraMap H Ω).comp (algebraMap O H)).toMonoidHom
  have ht (z : J → Additive Oˣ) : k (t z) = i (fun j => Additive.ofMul (u (z j).toMul)) :=
    modelGenericMap_toric_function e a b comm i hi t (fun _ => rfl) z
  obtain ⟨a, ha⟩ := lift_additive t k hk i u ht
  exact ⟨a, fun z => congrArg Additive.toMul (ha z)⟩
end Q484.Height
