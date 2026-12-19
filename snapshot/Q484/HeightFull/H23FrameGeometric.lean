import Q484.HeightFull.H23FrameNormal
import Q484.HeightFull.H23FrameFromSlope
import Q484.HeightFull.SingleKernel
import Q484.HeightFull.H23FrameCoord
import Q484.HeightFull.TorusGalois
import Q484.Height.WeierstrassUnits
import Q484.HeightFull.GeometricKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
noncomputable section
namespace Q484.Height
open Q484.HeightFull Q484.HeightFull.MarkedArchSigmaData

open Q484.Geometry IntegralTorus
attribute [local instance] weierstrassKernelUnits
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
  {S B : Over (Spec (.of K))} [GrpObj S] [IsCommMonObj S] [GrpObj B] [IsCommMonObj B]

theorem h23FrameGeometric (W : WeierstrassCurve.Affine K)
    {A : Type} [AddCommGroup A] [Infinite A] (identify : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ A)
    (f : S ⟶ B) [IsMonHom f]
    (sections : ∀ y : B.left, ∃ U : B.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ S.left, s ≫ f.left = U.ι)
    (incl : schemeTorus K Unit ⟶ S)
    (t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K))))
    (sq : IsPullback incl t f 1)
    (mul : ∀ a b : Additive Lˣ, unitPoint K L Unit (fun _ => a+b) ≫ incl =
      (unitPoint K L Unit (fun _ => a) ≫ incl) * (unitPoint K L Unit (fun _ => b) ≫ incl)) 
    [Algebra L ℂ]
    {g₂ : L} {X Y : A → L} {σ : ℂ → ℂ} {log : A → ℂ}
    (d : MarkedArchSigmaData (algebraMap L ℂ) g₂ X Y σ log)
    (q : A) (hq : q ≠ 0) (c : ℂ)
    {U : Over (Spec (.of K))} (j : U ⟶ B) [Mono j] (r : U ⟶ S) (hr : r ≫ f = j)
    (bad : Set A) (fin : bad.Finite)
    (avoid : ∀ a ∉ bad, a ≠ 0 ∧ a+q ≠ 0)
    (cover : ∀ a ∉ bad, ∃ u : Over.mk (fieldSpecMap K L) ⟶ U,
      identify (Additive.ofMul (u ≫ j)) = a)
    (slope : ∀ a b, a ∉ bad → b ∉ bad → a+b ∉ bad →
      ∀ u v w : Over.mk (fieldSpecMap K L) ⟶ U,
      identify (Additive.ofMul (u ≫ j)) = a →
      identify (Additive.ofMul (v ≫ j)) = b →
      identify (Additive.ofMul (w ≫ j)) = a+b →
      ∃ m : Additive Lˣ, Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl) =
        Additive.ofMul (u ≫ r) + Additive.ofMul (v ≫ r) - Additive.ofMul (w ≫ r) ∧
        (m.toMul : L) = (-algebraicSlope g₂ X Y a b - algebraicSlope g₂ X Y (a+b) q)⁻¹) :
    ∃ frame : schemePoints S (Over.mk (fieldSpecMap K L)) → ℂ,
      (∀ m : Additive Lˣ, frame (Additive.ofMul (unitPoint K L Unit (fun _ => m) ≫ incl)) =
        algebraMap L ℂ (m.toMul : L)) ∧
      (∀ y z, frame (y+z) = frame y * frame z *
        cubeValue (sigmaLead (thetaRigid c σ)) (log (identify (mapFieldPoints f y)))
          (log (identify (mapFieldPoints f z))) (log q)) ∧
      ∀ u : Over.mk (fieldSpecMap K L) ⟶ U,
        identify (Additive.ofMul (u ≫ j)) ∉ bad → frame (Additive.ofMul (u ≫ r)) = 1 := by
  obtain ⟨i,hi,onto,inj,ker,_⟩ := single_kernel_fields W identify f sections incl t sq mul
  obtain ⟨s,sec,_,lift⟩ := SigmaExtension.line_scheme_section f j r hr identify bad cover
  have point (a : A) (ha : a ∉ bad) :
      ∃ u : Over.mk (fieldSpecMap K L) ⟶ U,
        identify (Additive.ofMul (u ≫ j)) = a ∧ s a = Additive.ofMul (u ≫ r) := by
    obtain ⟨u,hu⟩ := cover a ha
    refine ⟨u,hu,?_⟩
    have h := h23FrameSection f j r hr identify bad s sec lift u (by rwa [hu])
    rwa [hu] at h
  have H := h23FrameFromSlope i (identify.toAddMonoidHom.comp (mapFieldPoints (L := L) f))
    inj ker onto d q hq c s bad fin sec (by
      intro a b ha hb hab _ _ _ _ _ _
      obtain ⟨u,hu,eu⟩ := point a ha
      obtain ⟨v,hv,ev⟩ := point b hb
      obtain ⟨w,hw,ew⟩ := point (a+b) hab
      obtain ⟨m,hm,he⟩ := slope a b ha hb hab u v w hu hv hw
      refine ⟨m,?_,he⟩
      rw [eu,ev,ew]
      rw [← hi m] at hm
      exact hm)
  obtain ⟨frame,origin,tr,norm,prod⟩ := H
  refine ⟨frame,?_,prod,h23FrameNormal f j r hr identify bad s sec lift frame
    (fun a ha => norm a ha (avoid a ha).1 (avoid a ha).2)⟩
  intro m
  rw [← hi m]
  change frame (i m) = _
  simpa only [add_zero,origin,mul_one] using tr m 0
#print axioms h23FrameGeometric
end Q484.Height
