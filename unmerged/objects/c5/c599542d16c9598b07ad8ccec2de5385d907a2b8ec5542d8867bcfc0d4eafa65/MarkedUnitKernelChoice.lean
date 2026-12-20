import Q484.HeightFull.MarkedUnitKernelBaseChange
import Q484.HeightFull.GeometricKernel
namespace Q484.Height.MarkedProjectionData
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency false
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]
    (π : T ⟶ B) (inc : schemeTorus K Unit ⟶ T)
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)

include sq in
theorem hpKernelChoice {X : Over (Spec (.of K))} {L : Type} [Field L]
    (p : schemePoints T X →+ schemePoints B X)
    (hp : ∀ x, (p x).toMul = x.toMul ≫ π)
    (e : (Unit → Additive Lˣ) → (X ⟶ schemeTorus K Unit))
    (he : Function.Bijective e)
    (mul : ∀ a b : Additive Lˣ, e (fun _ => a+b) ≫ inc =
      (e (fun _ => a) ≫ inc) * (e (fun _ => b) ≫ inc)) :
    ∃ κ : p.ker ≃+ Additive Lˣ, ∀ a, (κ.symm a).val.toMul = e (fun _ => a) ≫ inc := by
  let u : X ⟶ Over.mk (𝟙 (Spec (.of K))) := Over.homMk X.hom (Category.comp_id _)
  have ht (z : X ⟶ schemeTorus K Unit) : z ≫ t = u := by
    apply Over.OverMorphism.ext
    simpa [u] using Over.w (z ≫ t)
  let i : Additive Lˣ →+ schemePoints T X :=
    AddMonoidHom.mk' (fun a => Additive.ofMul (e (fun _ => a) ≫ inc))
      (fun a b => congrArg Additive.ofMul (mul a b))
  have hi (a) : (i a).toMul = e (fun _ => a) ≫ inc := rfl
  have hz (a) : i a ∈ p.ker := by
    apply AddMonoidHom.mem_ker.mpr
    apply Additive.toMul.injective
    rw [hp,hi,Category.assoc,sq.w,MonObj.comp_one,MonObj.comp_one]
    rfl
  let g := i.codRestrict p.ker hz
  have hg : Function.Bijective g := by
    constructor
    · intro a b h
      have eq : i a = i b := congrArg Subtype.val h
      have heq : e (fun _ => a) = e (fun _ => b) := by
        apply sq.hom_ext
        · rw [← hi,← hi,eq]
        · rw [ht,ht]
      exact congrFun (he.injective heq) ()
    · intro y
      have hw : y.val.toMul ≫ π = u ≫ (1 : Over.mk (𝟙 (Spec (.of K))) ⟶ B) := by
        rw [← hp,MonObj.comp_one,AddMonoidHom.mem_ker.mp y.property]
        rfl
      obtain ⟨z,hz'⟩ := he.surjective (sq.lift _ _ hw)
      refine ⟨z (),Subtype.ext ?_⟩
      change i (z ()) = y.val
      apply Additive.toMul.injective
      rw [hi,show (fun _ : Unit => z ()) = z by funext j; cases j; rfl,hz',sq.lift_fst]
  exact ⟨(AddEquiv.ofBijective g hg).symm,fun _ => rfl⟩

include sq in
theorem hpMarkedKernelChoice
    (p₀ : schemePoints T (Over.mk (𝟙 (Spec (.of K)))) →+
      schemePoints B (Over.mk (𝟙 (Spec (.of K)))))
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (hp₀ : ∀ x, (p₀ x).toMul = x.toMul ≫ π)
    (hp : ∀ x, (p x).toMul = x.toMul ≫ π)
    (mul₀ : ∀ a b : Additive Kˣ, unitSections K Unit (fun _ => a+b) ≫ inc =
      (unitSections K Unit (fun _ => a) ≫ inc) * (unitSections K Unit (fun _ => b) ≫ inc))
    (mul : ∀ a b : Additive Fˣ, unitPoint K F Unit (fun _ => a+b) ≫ inc =
      (unitPoint K F Unit (fun _ => a) ≫ inc) * (unitPoint K F Unit (fun _ => b) ≫ inc)) :
    ∃ (κ₀ : p₀.ker ≃+ Additive Kˣ) (κ : p.ker ≃+ Additive Fˣ),
    (∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc) ∧
    (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) := by
  obtain ⟨k,hk⟩ := hpKernelChoice π inc sq p₀ hp₀ (unitSections K Unit)
    (unitSections K Unit).bijective mul₀
  obtain ⟨l,hl⟩ := hpKernelChoice π inc sq p hp (unitPoint K F Unit) unitPoint_bijective mul
  exact ⟨k,l,hk,hl⟩
#print axioms hpMarkedKernelChoice
end Q484.Height.MarkedProjectionData
