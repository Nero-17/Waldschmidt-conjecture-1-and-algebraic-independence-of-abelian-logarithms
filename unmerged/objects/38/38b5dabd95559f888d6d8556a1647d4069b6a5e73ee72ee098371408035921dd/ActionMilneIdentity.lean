import Q484.HeightFull.ActionMilneComult
import Q484.HeightFull.ActionMilneKernel
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry CategoryTheory.Limits
open Q484.Height Q484.Height.IntegralTorus
open scoped CategoryTheory.MonObj
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
variable {K : Type} [Field K] [Algebra K ℂ]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T] [IsCommMonObj T]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))

theorem actionMilneIdentity (π : T ⟶ C.variety) [IsMonHom π]
    (inc : schemeTorus K Unit ⟶ T)
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from inc)]
    {t : schemeTorus K Unit ⟶ Over.mk (𝟙 (Spec (.of K)))}
    (sq : IsPullback inc t π 1)
    (law : Q484.JointCrystal.CurveFieldTorusLaw K)
    (L : Over C.variety.left) (i : Over.mk π.left ⟶ L)
    (M : E → Type) [∀ a, AddCommGroup (M a)] [∀ a, Module ℂ (M a)]
    (raw : ∀ a, M a → (Spec (.of ℂ) ⟶ L.left)) (one : M 0)
    (axis : ∀ l : ℂˣ, (unitPoint K ℂ Unit (fun _ => Additive.ofMul l) ≫ inc).left ≫ i.left =
      raw 0 ((l : ℂ) • one)) :
    (0 : G).toMul.left ≫ i.left = raw 0 one := by
  obtain ⟨rigid,heq,hmon⟩ := actionMilneKernel π inc sq
  have hm := actionKernel_mul π rigid (actionKernelLaw_of_group π rigid (actionMilneComult K law))
    (0 : Additive ℂˣ) 0
  rw [heq,zero_add] at hm
  have hu : (0 : G).toMul = unitPoint K ℂ Unit (fun _ => Additive.ofMul (1 : ℂˣ)) ≫ inc := by
    apply mul_left_cancel (a := unitPoint K ℂ Unit (fun _ => Additive.ofMul (1 : ℂˣ)) ≫ inc)
    change _ * 1 = _
    rw [mul_one]
    exact hm
  rw [hu,axis,Units.val_one,one_smul]

#print axioms actionMilneIdentity
end Q484.HeightFull
