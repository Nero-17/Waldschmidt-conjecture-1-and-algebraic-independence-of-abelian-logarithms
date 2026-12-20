import Q484.HeightFull.SingleKernel
import Q484.HeightFull.H23FrameCoord
import Q484.HeightFull.TorusGalois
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

theorem h23FrameExact (W : WeierstrassCurve.Affine K)
    {A : Type} [AddCommGroup A] (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (f : S ⟶ B) [IsMonHom f]
    (sections : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ S.left, s ≫ f.left = U.ι)
    (incl : schemeTorus K Unit ⟶ S)
    (t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K))))
    (sq : IsPullback incl t f 1)
    (mul : ∀ a b : Additive Lˣ, unitPoint K L Unit (fun _ => a+b) ≫ incl =
      (unitPoint K L Unit (fun _ => a) ≫ incl) * (unitPoint K L Unit (fun _ => b) ≫ incl)) 
    [Algebra L ℂ]
    (s : A → schemePoints S (Over.mk (fieldSpecMap K L)))
    (sec : ∀ x, identify (mapFieldPoints (L := L) f (s x)) = x) (base : s 0 = 0) :
    ∃ frame : schemePoints S (Over.mk (fieldSpecMap K L)) → ℂ, frame 0 = 1 ∧
      (∀ m : Additive Lˣ, ∀ y, frame (Additive.ofMul
        (unitPoint K L Unit (fun _ => m) ≫ incl) + y) =
          algebraMap L ℂ (m.toMul : L) * frame y) ∧
      ∀ x, frame (s x) = 1 := by
  obtain ⟨i, hi, _, inj, ker, _⟩ := single_kernel_fields W identify f sections incl t sq mul
  obtain ⟨frame, origin, trans, norm⟩ := Q484.Height.h23FrameCoord i
    (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) f)) inj ker s sec base
  refine ⟨frame, origin, ?_, norm⟩
  intro m y
  rw [← hi m]
  exact trans m y

#print axioms h23FrameExact
end Q484.Height
