import Q484.HeightFull.TorusChange
import Q484.HeightFull.SchemeFrames
import Q484.Readout.SchemeGrid

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open Q484.Geometry Q484.Readout IntegralTorus

variable {K L I J : Type} [Field K] [Field L] [Algebra K L]
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000

theorem unitPoint_bijective : Function.Bijective (unitPoint K L J) := by
  let e := (Equiv.piCongrRight (fun _ : J => (Additive.toMul : Additive Lˣ ≃ Lˣ))).trans
    (torusRepresentable (K := K) («ι» := J) (L := L))
  constructor
  · intro a b h
    apply e.injective
    have he : Spec.map (CommRingCat.ofHom (e a).toRingHom) =
        Spec.map (CommRingCat.ofHom (e b).toRingHom) :=
      congrArg (fun p : Over.mk (fieldSpecMap K L) ⟶ schemeTorus K J => p.left) h
    exact AlgHom.ext fun x => ConcreteCategory.congr_hom (Spec.map_injective he) x
  · intro y
    let f := Spec.preimage y.left
    have hf : Spec.map f = y.left := Spec.map_preimage _
    have hw := Over.w y
    change y.left ≫ Spec.map (CommRingCat.ofHom (algebraMap K (torusRing K J))) =
      Spec.map (CommRingCat.ofHom (algebraMap K L)) at hw
    rw [← hf, ← Spec.map_comp] at hw
    have hmap := Spec.map_injective hw
    let φ : torusRing K J →ₐ[K] L :=
      { f.hom with commutes' := fun x => ConcreteCategory.congr_hom hmap x }
    refine ⟨e.symm φ, Over.OverMorphism.ext ?_⟩
    change Spec.map (CommRingCat.ofHom (e (e.symm φ)).toRingHom) = y.left
    rw [e.apply_symm_apply]
    exact hf

variable {G B Z : Over (Spec (.of K))} [GrpObj G] [GrpObj B] [GrpObj Z]

theorem geometric_kernel (π : G ⟶ Z) (pr : I → (Z ⟶ B)) [∀ s, IsMonHom (pr s)]
    (fan : IsLimit (Fan.mk (f := fun _ : I => B) Z pr))
    (sections : ∀ y : Z.left, ∃ U : Z.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ G.left, s ≫ π.left = U.ι)
    (incl : schemeTorus K J ⟶ G) (t : schemeTorus K J ⟶ Over.mk (𝟙 (Spec (.of K))))
    (sq : IsPullback incl t π 1)
    (i : (J → Additive Lˣ) →+ fieldRows G L)
    (p : fieldRows G L →+ (I → fieldRows B L))
    (hi : ∀ z, (i z).toMul = unitPoint K L J z ≫ incl)
    (hp : ∀ x s, (p x s).toMul = x.toMul ≫ π ≫ pr s) :
    Function.Injective i ∧ Function.Surjective p ∧ ∀ y, p y = 0 ↔ ∃ z, i z = y := by
  let u : Over.mk (fieldSpecMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
    Over.homMk _ (Category.comp_id _)
  have ht (z : J → Additive Lˣ) : unitPoint K L J z ≫ t = u := by
    apply Over.OverMorphism.ext
    simpa [u] using Over.w (unitPoint K L J z ≫ t)
  refine ⟨?_,?_,?_⟩
  · intro a b h
    apply (unitPoint_bijective (K := K) (L := L) (J := J)).injective
    apply sq.hom_ext
    · rw [← hi,← hi,h]
    · rw [ht,ht]
  · intro y
    obtain ⟨x,hx⟩ := local_section_surjective (fieldSpecMap K L) π sections
      (Fan.IsLimit.lift fan (fun s => (y s).toMul))
    refine ⟨Additive.ofMul x, funext fun s => Additive.toMul.injective ?_⟩
    rw [hp,← Category.assoc]
    exact (congrArg (· ≫ pr s) hx).trans (Fan.IsLimit.fac fan (fun a => (y a).toMul) s)
  intro y
  constructor
  · intro h
    have hw : y.toMul ≫ π = u ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ Z) := by
      apply fan.hom_ext
      rintro ⟨s⟩
      change (y.toMul ≫ π) ≫ pr s = (u ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ Z)) ≫ pr s
      rw [Category.assoc,← hp,h,Category.assoc,MonObj.one_comp,MonObj.comp_one]
      rfl
    obtain ⟨z,hz⟩ := unitPoint_bijective.surjective (sq.lift _ _ hw)
    refine ⟨z,Additive.toMul.injective ?_⟩
    rw [hi,hz,sq.lift_fst]
  · rintro ⟨z,rfl⟩
    funext s
    apply Additive.toMul.injective
    rw [hp,hi,← Category.assoc,Category.assoc (unitPoint K L J z),sq.w,
      Category.assoc,Category.assoc,MonObj.one_comp,MonObj.comp_one,MonObj.comp_one]
    rfl

end Q484.Height


