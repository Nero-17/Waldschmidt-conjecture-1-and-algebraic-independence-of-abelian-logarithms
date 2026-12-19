import Q484.Crystal.ExceptionNeroFirstCMShiftCoverN7
import Q484.Crystal.ExceptionNeroFirstCMShiftBasisN7
import Q484.Crystal.ExceptionNeroFirstCMShiftDeltaN7
namespace Q484.Crystal.NeroFirstCopy
open Module KaehlerDifferential
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMShiftTwo {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ζ π : K) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1) (T : Module.End K H) :
    let W := firstCMCurve ζ
    letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
    ∀ (c : H ≃ₗ[K] (curveCech K W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)).homology),
    let e := (traceTransportBasis W).equiv.trans c.symm
    let P := Classical.choose (firstCMShiftCover ζ hz)
    c (T (e (1,0))) = P.homologyMap () () (c (e (1,0))) →
    c (T (e (0,1))) = P.homologyMap () () (c (e (0,1))) →
    ∃ b : Basis (Fin 2) K H,
      (∀ x y, P.left.pull () (x • D K W.CoordinateRing y) =
        P.left.f () x • D K W.CoordinateRing (P.left.f () y)) ∧
      P.left.f () (traceFrobX W) = algebraMap K W.CoordinateRing (ζ^2) * (traceFrobX W+1) ∧
      P.left.f () (traceFrobY W) = traceFrobY W ∧
      (∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
        P.homologyMap () () ((traceTransportBasis W).equiv x)) ∧
      b 0 = π⁻¹ • e (1,0) ∧ b 1 = π⁻¹ • e (1,0) + π • e (0,1) := by
  intro W
  letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro c e P nat0 nat1
  have hn : π ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hp
    rw [sub_eq_zero.mp hp.symm] at hz
    norm_num at hz
  obtain ⟨h,hx,hy,_,_⟩ := Classical.choose_spec (firstCMShiftCover ζ hz)
  obtain ⟨b,h0,h1⟩ := firstCMScaleBasisN7 e π hn
  refine ⟨b,h,hx,hy,?_,h0,h1⟩
  intro x
  have eq : c (T (e x)) = P.homologyMap () () (c (e x)) := by
    have split : x = x.1 • ((1,0) : K × K) + x.2 • ((0,1) : K × K) := by
      apply Prod.ext <;> simp
    rw [split]
    simp only [map_add,map_smul,nat0,nat1]
  simpa [e] using eq
#print axioms firstCMShiftTwo
end Q484.Crystal.NeroFirstCopy