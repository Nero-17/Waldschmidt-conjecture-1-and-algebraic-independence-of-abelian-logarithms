import Q484.Crystal.ExceptionNeroFirstCMShiftActualN7
namespace Q484.Crystal.NeroFirstCopy
open KaehlerDifferential
set_option maxHeartbeats 5200000
set_option backward.isDefEq.respectTransparency true
def firstCMCurve {O : Type} [CommRing O] (ζ : O) : WeierstrassCurve.Affine O :=
  ⟨0,1-ζ^2,0,-ζ^2,0⟩

theorem firstCMCurveRed {O k : Type} [CommRing O] [Field k] [CharP k 3]
    (red : O →+* k) (ζ : O) (hζ : ζ^3=1) :
    (firstCMCurve ζ).map red = ⟨0,0,0,-1,0⟩ ∧
    ∀ X : O, red (ζ^2*(X+1)) = red X + 1 := by
  have h := firstCMPositive red ζ hζ 0
  simp only [map_mul,map_add,map_zero,map_one,zero_add,mul_one] at h
  refine ⟨?_,firstCMPositive red ζ hζ⟩
  rw [WeierstrassCurve.ext_iff]
  simp [firstCMCurve,h]

theorem firstCMCurveActual {R H : Type} [Field R] [CharZero R]
    [AddCommGroup H] [Module R H] {L M J : Type*}
    (ζ π : R) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1)
    [good : (firstCMCurve ζ).IsElliptic] :
    let W := firstCMCurve ζ
    let u := ζ^2
    ∀ (P : PrimitiveCover R W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W)
      W.CoordinateRing (pdInfinityRing W) (pdAffineIntersection W) L M J)
    (i : L) (j : M)
    (h : ∀ x y, P.left.pull i (x • D R W.CoordinateRing y) =
      P.left.f i x • D R W.CoordinateRing (P.left.f i y))
    (hx : P.left.f i (traceFrobX W) = algebraMap R W.CoordinateRing u * (traceFrobX W+1))
    (hy : P.left.f i (traceFrobY W) = traceFrobY W)
    (e : (R × R) ≃ₗ[R] H) (T : Module.End R H)
    (nat : ∀ x, (traceTransportBasis W).equiv (e.symm (T (e x))) =
      P.homologyMap i j ((traceTransportBasis W).equiv x)),
    T (π⁻¹ • e (1,0)) = u • (π⁻¹ • e (1,0)) ∧
    T (π⁻¹ • e (1,0) + π • e (0,1)) = u^2 • (π⁻¹ • e (1,0) + π • e (0,1)) := by
  intro W u P i j h hx hy e T nat
  have h3 : ζ^3=1 := by linear_combination (ζ-1)*hz
  have hr : π^2*u = 1-u := by unfold u; rw [hp]; linear_combination h3
  have h₂ : π^2*(1-u) = -3 := by unfold u; rw [hp]; linear_combination hz - h3
  have hn : π ≠ 0 := by intro he; rw [he] at h₂; norm_num at h₂
  have h₄ : π^4*(-u) = 3 := by linear_combination -π^2*hr - h₂
  have hu : u^3=1 := by unfold u; rw [← pow_mul,mul_comm,pow_mul,h3,one_pow]
  exact firstCMShiftActual W P i j π u hn hu hr rfl h₂ h₄ h hx hy e T nat
#print axioms firstCMCurveActual
#print axioms firstCMCurveRed
end Q484.Crystal.NeroFirstCopy