import Q484.HeightFull.TorusGalois

namespace Q484.Height.MarkedProjectionData
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 3000000
variable {K F : Type} [Field K] [Field F] [Algebra K F]
    {B T : Over (Spec (CommRingCat.of K))} [GrpObj B] [IsCommMonObj B]
    [GrpObj T] [IsCommMonObj T]

theorem hpUnitBaseChange (K F J : Type) [Field K] [Field F] [Algebra K F]
    (z : J → Additive Kˣ) :
    fieldPointArrow K F ≫ unitSections K J z =
      unitPoint K F J (fun j => Additive.ofMul (Units.map (algebraMap K F).toMonoidHom
        (z j).toMul)) := by
  apply Over.OverMorphism.ext
  exact unitSections_change K F J z

theorem hpKernelBaseChange
    (p₀ : schemePoints T (Over.mk (𝟙 (Spec (.of K)))) →+
      schemePoints B (Over.mk (𝟙 (Spec (.of K)))))
    (κ₀ : p₀.ker ≃+ Additive Kˣ)
    (p : schemePoints T (Over.mk (fieldSpecMap K F)) →+ schemePoints B (Over.mk (fieldSpecMap K F)))
    (κ : p.ker ≃+ Additive Fˣ) (inc : schemeTorus K Unit ⟶ T)
    (hi₀ : ∀ a, (κ₀.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc)
    (hi : ∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc)
    (x : p₀.ker) (y : p.ker) (he : restrictPoints T (fieldPointArrow K F) x.val = y.val) :
    Units.map (algebraMap K F).toMonoidHom (κ₀ x).toMul = (κ y).toMul := by
  let a := Additive.ofMul (Units.map (algebraMap K F).toMonoidHom (κ₀ x).toMul)
  have ha : κ.symm a = y := by
    apply Subtype.ext
    rw [← he]
    apply Additive.toMul.injective
    change (κ.symm a).val.toMul = fieldPointArrow K F ≫ x.val.toMul
    have hx := hi₀ (κ₀ x)
    rw [κ₀.symm_apply_apply] at hx
    rw [hi,hx,← Category.assoc,hpUnitBaseChange]
  have hb := congrArg κ ha
  rw [κ.apply_symm_apply] at hb
  exact congrArg Additive.toMul hb

#print axioms hpKernelBaseChange
end Q484.Height.MarkedProjectionData
