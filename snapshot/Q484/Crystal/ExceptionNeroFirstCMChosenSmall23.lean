import Q484.Crystal.ExceptionNeroFirstCMShiftTwoN7
import Q484.Crystal.LocalCM23
namespace Q484.Crystal.NeroFirstCopy
open Module KaehlerDifferential
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMChosenSmall23 {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ζ π : K) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1) (T : Module.End K H)
    (S : Subfield K) (hπ : π ∈ S) {ι : Type} (Z : ι → Type)
    [∀ l, AddCommGroup (Z l)] [∀ l, Module K (Z l)]
    (f : ∀ l, Basis (Fin 2) K (Z l)) (y : ∀ l, H ≃ₗ[K] Z l) :
    let W := firstCMCurve ζ
    letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
    ∀ (c : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology),
    let e := (traceTransportBasis W).equiv.trans c.symm
    let P := Classical.choose (firstCMShiftCover ζ hz)
    ∀ (h₀ : c (T (e (1,0))) = P.homologyMap () () (c (e (1,0))))
      (h₁ : c (T (e (0,1))) = P.homologyMap () () (c (e (0,1)))),
    let b := Classical.choose (firstCMShiftTwo ζ π hz hp T c h₀ h₁)
    (∀ l r, (f l).repr (y l (e (1,0))) r ∈ S) →
    (∀ l r, (f l).repr (y l (e (0,1))) r ∈ S) →
    ∀ l r s, (LinearMap.toMatrix b (f l) (y l).toLinearMap).transpose r s ∈ S := by
  intro W
  letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro c e P h₀ h₁ b hu hv l r s
  have hb := (Classical.choose_spec (firstCMShiftTwo ζ π hz hp T c h₀ h₁)).2.2.2.2
  rw [Matrix.transpose_apply, LinearMap.toMatrix_apply]
  exact localCM23 S (((f l).coord s).comp (y l).toLinearMap) (e (1,0)) (e (0,1)) π
    hπ (hu l s) (hv l s) b hb.1 hb.2 r
#print axioms firstCMChosenSmall23
end Q484.Crystal.NeroFirstCopy
