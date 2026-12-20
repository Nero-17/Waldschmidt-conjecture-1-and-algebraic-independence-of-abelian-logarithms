import Q484.HeightFull.MarkedUnitOpenSectionLaw

namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
set_option maxHeartbeats 1800000
variable {K F : Type} [Field K] [Field F]
    {B T U : Over (Spec (CommRingCat.of K))} [GrpObj B] [GrpObj T]
    [IsCommMonObj B] [IsCommMonObj T]
    {f : Spec (.of F) ⟶ Spec (.of K)}

variable (π : T ⟶ B) (incl : U ⟶ B) (s : U ⟶ T) (hs : s ≫ π = incl)
    (p : (schemePoints T (Over.mk f)) →+ (schemePoints B (Over.mk f))) (hp : ∀ y : (schemePoints T (Over.mk f)), (p y).toMul = y.toMul ≫ π)
    (κ : p.ker ≃+ Additive Fˣ) {a b : (schemePoints B (Over.mk f))} {u v w : Over.mk f ⟶ U}
    (hu : u ≫ incl = a.toMul) (hv : v ≫ incl = b.toMul) (hw : w ≫ incl = (a+b).toMul)

include hs hp hu hv hw in
theorem markedOpenKernel :
    (Additive.ofMul (u ≫ s) : (schemePoints T (Over.mk f))) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) ∈ p.ker := by
  have proj (x : (schemePoints B (Over.mk f))) (t : Over.mk f ⟶ U) (h : t ≫ incl = x.toMul) :
      p (Additive.ofMul (t ≫ s)) = x := by
    apply Additive.toMul.injective
    rw [hp]
    change (t ≫ s) ≫ π = x.toMul
    rw [Category.assoc,hs,h]
  rw [AddMonoidHom.mem_ker]
  rw [map_sub,map_add,proj a u hu,proj b v hv,proj (a+b) w hw,sub_self]

noncomputable def markedOpenValue (hu : u ≫ incl = a.toMul) (hv : v ≫ incl = b.toMul)
    (hw : w ≫ incl = (a+b).toMul) : Additive Fˣ :=
  κ ⟨_,markedOpenKernel π incl s hs p hp hu hv hw⟩

theorem markedOpenValue_iff (m : Additive Fˣ) :
    (Additive.ofMul (u ≫ s) : (schemePoints T (Over.mk f))) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) =
      (κ.symm m).val ↔ markedOpenValue π incl s hs p hp κ hu hv hw = m := by
  unfold markedOpenValue
  rw [← κ.apply_symm_apply m,κ.symm_apply_apply,κ.injective.eq_iff]
  exact ⟨fun e => Subtype.ext e,fun e => congrArg Subtype.val e⟩

theorem markedOpenValue_spec :
    (Additive.ofMul (u ≫ s) : (schemePoints T (Over.mk f))) + Additive.ofMul (v ≫ s) - Additive.ofMul (w ≫ s) =
      (κ.symm (markedOpenValue π incl s hs p hp κ hu hv hw)).val :=
  (markedOpenValue_iff π incl s hs p hp κ hu hv hw _).mpr rfl

#print axioms markedOpenValue_spec
end Q484.HeightFull



