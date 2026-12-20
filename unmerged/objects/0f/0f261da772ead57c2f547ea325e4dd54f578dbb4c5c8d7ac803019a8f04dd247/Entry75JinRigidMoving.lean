import Q484.JointCrystal.Entry75JinRigidTransport
import Q484.JointCrystal.CurveComplexPresentation
import Q484.Height.WeierstrassKernel
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Geometry Q484.Height WeierstrassCurve.Affine
attribute [local instance] weierstrassKernelAction
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
noncomputable section
variable {K L I T : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L]
    [Algebra L ℂ] [Algebra K ℂ] [IsScalarTower K L ℂ] [IsAlgClosed L] [DecidableEq K]
    {W : WeierstrassCurve.Affine K} (moving : CurvePresentation W L)
    (hb : letI := weierstrassAction W L
          ∀ (g : L ≃ₐ[K] L) z, moving.b (g • z) = g • moving.b z)
    (P : I → W.Point) (l : Nat.Primes) (j : I)
    [AddCommGroup T] [DistribMulAction (weierstrassKernel W L l.val) T]

include hb in
theorem jinRigidKernel (g : weierstrassKernel W L l.val) (x : moving.A.pointsOver L) :
    moving.b (g • x) = g • moving.b x := hb g.val x

def entry75JinRigidMoving (i : Additive Lˣ →+ T) (p : T →+ moving.A.pointsOver L)
    (e : killedBy l.val (W.baseChange L).Point →+
      (killedBy l.val (W.baseChange L).Point →+ killedBy l.val (Additive Lˣ)))
    (C : WindowRigidSection l.val (moving.b.symm (weierstrassBasePoint W L (P j)))
      (jinRigidIndex l.val moving.b _ ⟨moving.tower P l 0 j,moving.start P l j⟩)
      (jinRigidFixed moving.b (jinRigidKernel moving hb l) _ (weierstrassKernel_base W L l.val (P j)))
      i p (jinRigidPair l.val moving.b e)) :
    WindowRigidSection l.val (weierstrassBasePoint W L (P j))
      ⟨moving.tower P l 0 j,moving.start P l j⟩ (weierstrassKernel_base W L l.val (P j))
      i (moving.b.toAddMonoidHom.comp p) e :=
  entry75JinRigidTransport l.val moving.b (jinRigidKernel moving hb l) _ _ _ i p e C
#print axioms entry75JinRigidMoving
end
end Q484.JointCrystal
