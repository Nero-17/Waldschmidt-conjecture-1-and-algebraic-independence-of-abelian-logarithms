import Q484.SingleCrystal.ChainSigmaSectionKernel
import Q484.SingleCrystal.ChainSigmaSectionDescent
import Q484.SingleCrystal.ChainRootKernelGalois
import Q484.SingleCrystal.WindowLineSections
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Readout Q484.Mixed
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
variable {K F L : Type} [Field K] [Field F] [Field L] [Algebra K F] [Algebra K L]
  [Algebra F L] [IsScalarTower K F L]
  {G A B : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G] [GrpObj A] [IsCommMonObj A]
  [GrpObj B] [IsCommMonObj B]
  [GrpObj (schemeTorus K Unit)] [IsCommMonObj (schemeTorus K Unit)]

theorem chainSigmaSectionGalois [Normal K F] [IsGalois F L] [Normal K L]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      schemeTorusPoints K R Unit (fun _ => x * y) =
        schemeTorusPoints K R Unit (fun _ => x) * schemeTorusPoints K R Unit (fun _ => y))
    (i : schemeTorus K Unit ⟶ A) [IsMonHom i] [Mono i]
    (f : A ⟶ B) [IsMonHom f]
    (κ : (mapFieldPoints (L:=F) f).ker ≃+ Additive Fˣ)
    (hk : ∀ t, (κ.symm t).val = curveTorusInjection F mul i t)
    (k : (mapFieldPoints (L:=L) f).ker ≃+ Additive Lˣ)
    (hl : ∀ t, (k.symm t).val = curveTorusInjection L mul i t)
    (charts : ∀ a : B.left, ∃ U : B.left.Opens, a ∈ U ∧
      ∃ σ : openSource B U ⟶ A, σ ≫ f = openArrow B U)
    (r : fieldRows B L → fieldRows A L) (hr : ∀ a, mapFieldPoints f (r a) = a)
    (eqv : ∀ (g : L ≃ₐ[K] L) a, g • r a = r (g • a)) :
    ∃ s : fieldRows B F → fieldRows A F, (∀ a, mapFieldPoints f (s a) = a) ∧
      (∀ a, towerPoints K F L A (s a) = r (towerPoints K F L B a)) ∧
      ∀ (g : F ≃ₐ[K] F) a, g • s a = s (g • a) := by
  have sur : Function.Surjective (mapFieldPoints (L:=F) f) := by
    intro a
    obtain ⟨U,ha,σ,hσ⟩ := charts (a.toMul.left (⊥ : PrimeSpectrum F))
    refine ⟨Additive.ofMul (liftOpenPoint U a.toMul ha ≫ σ),?_⟩
    exact congrArg Additive.ofMul ((Category.assoc _ σ f).trans
      ((congrArg (fun b => liftOpenPoint U a.toMul ha ≫ b) hσ).trans (liftOpenPoint_fac U a.toMul ha)))
  let action : (L ≃ₐ[F] L) → fieldRows A L →+ fieldRows A L := fun g =>
    AddMonoidHom.mk' (fun y => g.restrictScalars K • y) (fun _ _ => smul_add _ _ _)
  have fixed (C : Over (Spec (.of K))) [GrpObj C] [IsCommMonObj C] (g : L ≃ₐ[F] L) (y : fieldRows C F) :
      g.restrictScalars K • towerPoints K F L C y = towerPoints K F L C y := by
    have eq : (g.restrictScalars K).restrictNormal F = 1 := by
      ext x
      apply (algebraMap F L).injective
      rw [AlgEquiv.restrictNormal_commutes]
      exact g.commutes x
    rw [← towerPoints_commutes K F L C,eq,one_smul]
  have comm (y : fieldRows A F) : mapFieldPoints f (towerPoints K F L A y) =
      towerPoints K F L B (mapFieldPoints f y) :=
    congrArg Additive.ofMul (Category.assoc (towerArrow K F L) y.toMul f)
  obtain ⟨s,hs,sec⟩ := chainSigmaSectionDescent (mapFieldPoints f) κ sur (mapFieldPoints f) k r hr
    (towerPoints K F L B) (towerPoints K F L A) comm (chainSigmaSectionKernel mul i f κ hk k hl)
    action (fixed A) (fun g a => (eqv _ _).trans (congrArg r (fixed B g a)))
    (fun g x hx => chainRootKernelMap (H:=fun _ : Unit => A) mul (fun _ => i) (fun _ => f)
      (fun _ => k) (fun _ => hl) (g.restrictScalars K) () x x hx)
  refine ⟨s,hs,sec,?_⟩
  intro g a
  obtain ⟨σ,rfl⟩ := AlgEquiv.restrictNormalHom_surjective L g
  apply towerPoints_injective K F L A
  change towerPoints K F L A (σ.restrictNormal F • s a) =
    towerPoints K F L A (s (σ.restrictNormal F • a))
  rw [towerPoints_commutes K F L A σ,sec,eqv,sec,towerPoints_commutes K F L B σ]
#print axioms chainSigmaSectionGalois
end Q484.JointCrystal
