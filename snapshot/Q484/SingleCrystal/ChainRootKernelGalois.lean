import Q484.SingleCrystal.ChainRootPureKernel
import Q484.JointCrystal.CurveFieldTorusGalois
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K F J : Type} [Field K] [Field F] [Algebra K F]
  {H : J → Over (Spec (.of K))} {B : Over (Spec (.of K))}
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [GrpObj B] [IsCommMonObj B]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]
  (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
  (inc : ∀ j, schemeTorus K Unit ⟶ H j) [∀ j, IsMonHom (inc j)] [∀ j, Mono (inc j)]
  (f : ∀ j, H j ⟶ B) [∀ j, IsMonHom (f j)]

theorem chainRootKernelMap
    (κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ)
    (hk : ∀ j t, ((κ j).symm t).val = curveTorusInjection F mul (inc j) t)
    (g : F ≃ₐ[K] F) (j : J) (x y : (mapFieldPoints (L:=F) (f j)).ker)
    (h : g • x.val = y.val) :
    g ((κ j x).toMul : F) = ((κ j y).toMul : F) := by
  have e (z : (mapFieldPoints (L:=F) (f j)).ker) :
      curveTorusInjection F mul (inc j) (κ j z) = z.val := by
    rw [← hk, AddEquiv.symm_apply_apply]
  have eq : Additive.ofMul (Units.map g.toRingEquiv.toRingHom.toMonoidHom (κ j x).toMul) =
      κ j y := by
    apply curve_torus_injective mul (inc j)
    exact (curveFieldEquiv_map_galois mul (inc j) g (κ j x)).trans
      ((congrArg (fun z => g • z) (e x)).trans (h.trans (e y).symm))
  exact congrArg (fun z : Additive Fˣ => (z.toMul : F)) eq

theorem chainRootKernelGalois
    (zero : ∀ j, inc j ≫ f j = 1)
    (ex : ∀ j U (a : U ⟶ H j), a ≫ f j = 1 → ∃ b, b ≫ inc j = a) :
    ∃ κ : ∀ j, (mapFieldPoints (L:=F) (f j)).ker ≃+ Additive Fˣ,
      (∀ j t, ((κ j).symm t).val = curveTorusInjection F mul (inc j) t) ∧
      ∀ (g : F ≃ₐ[K] F) j (x y : (mapFieldPoints (L:=F) (f j)).ker),
      g • x.val = y.val → g ((κ j x).toMul : F) = ((κ j y).toMul : F) := by
  choose κ hk using fun j => chainRootPureKernel (F:=F) mul (inc j) (f j) (zero j) (ex j)
  exact ⟨κ,hk,chainRootKernelMap mul inc f κ hk⟩

#print axioms chainRootKernelMap
#print axioms chainRootKernelGalois
end Q484.JointCrystal
