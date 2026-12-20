import Q484.SignedFull.DirectPsiRawWindowVector
import Q484.HeightFull.MarkedOrbitLift
namespace Q484.Signed.Direct
open Q484.Height Q484.Height.MarkedProjection Q484.Crystal Q484.HeightFull Q484.JointCrystal
open Q484.Geometry Q484.AddSection CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 2200000
set_option backward.isDefEq.respectTransparency false
variable {I G K F : Type} [LinearOrder I] [AddCommGroup G] [Field K] [NumberField K]
    [Field F] [NumberField F] [Algebra K F] {N : ℕ} [NeZero N]
    (M₁ : ManyNodeVectorModel K) (basis : killedBy N G ≃+ TorsionCoords I N)
    (pv : G →+ (I → M₁.E.ambientPoints F))

theorem psiWindowPVCenter
    (project : ∀ (b : PairIndex I → ZMod N) (i : I), M₁.E.project _ (pv (basis.symm (0,b)).val i) = 0)
    (b : PairIndex I → ZMod N) : pv (basis.symm (0,b)).val = 0 := by
  funext i
  have hk : N • pv (basis.symm (0,b)).val i = 0 := by
    have he : N • pv (basis.symm (0,b)).val = 0 := by
      rw [← map_nsmul,show N • (basis.symm (0,b)).val = 0 from (basis.symm (0,b)).property,map_zero]
    exact congrFun he i
  let z : killedBy N (M₁.E.ambientPoints F) := ⟨_,hk⟩
  have hz : z = 0 := by
    apply (markedTorsionBijective M₁.E M₁.e F N (NeZero.pos N)).injective
    rw [map_zero]
    exact Subtype.ext (project b i)
  exact congrArg Subtype.val hz

theorem psiWindowPVCenter_basis
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (h : ∀ (a : TorsionCoords I N) (i : I), M₁.E.project _ (pv (basis.symm a).val i) = (β₁.symm (a.1 i)).val)
    (b : PairIndex I → ZMod N) : pv (basis.symm (0,b)).val = 0 := by
  apply psiWindowPVCenter M₁ basis pv _ b
  intro c i
  rw [h]
  change (β₁.symm 0).val = 0
  rw [map_zero]
  rfl

theorem psiWindowBetaCenter (kill : ∀ b, pv (basis.symm (0,b)).val = 0) (j : PairIndex I)
    (good : G → Prop) (b : PairIndex I → ZMod N) (a : G) (_ha : good a) :
    M₁.value (pv ((basis.symm (0,b)).val+a) j.val.1) = M₁.value (pv a j.val.1) := by
  rw [map_add,kill,zero_add]
#print axioms psiWindowPVCenter_basis
#print axioms psiWindowBetaCenter
end Q484.Signed.Direct
