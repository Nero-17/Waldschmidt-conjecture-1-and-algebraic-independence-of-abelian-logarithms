import Q484.HeightFull.TorusProduct
import Q484.HeightFull.TorusChange
import Q484.Geometry.Galois
import Q484.Height.WeierstrassUnits
import Q484.HeightFull.GeometricKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height

open Q484.Geometry IntegralTorus
attribute [local instance] weierstrassKernelUnits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  {S B : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S] [GrpObj B] [IsCommMonObj B]

theorem single_kernel_fields (W : WeierstrassCurve.Affine K)
    {A : Type} [AddCommGroup A] (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (f : S ⟶ B) [IsMonHom f]
    (sections : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ S.left, s ≫ f.left = U.ι)
    (incl : schemeTorus K Unit ⟶ S)
    (t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K))))
    (sq : IsPullback incl t f 1)
    (mul : ∀ a b : Additive Lˣ, unitPoint K L Unit (fun _ => a+b) ≫ incl =
      (unitPoint K L Unit (fun _ => a) ≫ incl) * (unitPoint K L Unit (fun _ => b) ≫ incl)) :
    ∃ i : Additive Lˣ →+ schemePoints S (Over.mk (fieldSpecMap K L)),
      (∀ z, (i z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl) ∧
      Function.Surjective (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) f)) ∧
      Function.Injective i ∧
      (∀ y, identify (mapFieldPoints (L := L) f y) = 0 ↔ ∃ z, i z = y) ∧
      (∀ l : Nat.Primes, ∀ (g : weierstrassKernel W L l.val) z, i (g • z) = g • i z) := by
  let i : Additive Lˣ →+ schemePoints S (Over.mk (fieldSpecMap K L)) :=
    AddMonoidHom.mk' (fun z => Additive.ofMul (unitPoint K L Unit (fun _ => z) ≫ incl))
      (fun a b => congrArg Additive.ofMul (mul a b))
  have hi (z : Additive Lˣ) : (i z).toMul = unitPoint K L Unit (fun _ => z) ≫ incl := rfl
  let u : Over.mk (fieldSpecMap K L) ⟶ Over.mk (𝟙 (Spec (.of K))) :=
    Over.homMk _ (Category.comp_id _)
  have ht (z : Additive Lˣ) : unitPoint K L Unit (fun _ => z) ≫ t = u := by
    apply Over.OverMorphism.ext
    simpa [u] using Over.w (unitPoint K L Unit (fun _ => z) ≫ t)
  refine ⟨i, hi, ?_, ?_, ?_, ?_⟩
  · intro a
    obtain ⟨x,hx⟩ := local_section_surjective (fieldSpecMap K L) f sections (identify.symm a).toMul
    refine ⟨Additive.ofMul x, ?_⟩
    exact (congrArg identify (Additive.toMul.injective hx)).trans (identify.apply_symm_apply a)
  · intro a b h
    have he : unitPoint K L Unit (fun _ => a) = unitPoint K L Unit (fun _ => b) := by
      apply sq.hom_ext
      · rw [← hi, ← hi, h]
      · rw [ht, ht]
    exact congrFun (unitPoint_bijective.injective he) ()
  · intro y
    rw [map_eq_zero_iff _ identify.injective]
    constructor
    · intro h
      have hw : y.toMul ≫ f = u ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
        rw [MonObj.comp_one]
        exact congrArg Additive.toMul h
      obtain ⟨z,hz⟩ := unitPoint_bijective.surjective (sq.lift _ _ hw)
      refine ⟨z (), Additive.toMul.injective ?_⟩
      rw [hi, show (fun _ : Unit => z ()) = z by funext j; cases j; rfl, hz, sq.lift_fst]
    · rintro ⟨z,rfl⟩
      apply Additive.toMul.injective
      change (i z).toMul ≫ f = _
      rw [hi, Category.assoc, sq.w, MonObj.comp_one, MonObj.comp_one]
      rfl
  · intro l g z
    apply Additive.toMul.injective
    change (i _).toMul = galoisArrow g.val ≫ (i z).toMul
    rw [hi, hi, ← Category.assoc, unitPoint_galois]
    rfl

end Q484.Height
