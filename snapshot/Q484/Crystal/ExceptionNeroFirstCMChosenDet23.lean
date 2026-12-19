import Q484.Crystal.ExceptionNeroFirstCMChosenSmall23
namespace Q484.Crystal.NeroFirstCopy
open Module KaehlerDifferential
set_option maxHeartbeats 7000000
set_option backward.isDefEq.respectTransparency true
theorem firstCMChosenDet23 {K H : Type} [Field K] [CharZero K] [AddCommGroup H] [Module K H]
    (ζ π : K) (hz : ζ^2+ζ+1=0) (hp : π^2=ζ-1) (T : Module.End K H)
    {ι : Type} (Z : ι → Type)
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
    (∀ l, (f l).repr (y l (e (1,0))) 0 * (f l).repr (y l (e (0,1))) 1 -
      (f l).repr (y l (e (1,0))) 1 * (f l).repr (y l (e (0,1))) 0 = 1) →
    ∀ l, (LinearMap.toMatrix b (f l) (y l).toLinearMap).transpose.det = 1 := by
  intro W
  letI : W.IsElliptic := firstCMCurveEllipticN7 ζ hz
  intro c e P h₀ h₁ b h l
  have hb := (Classical.choose_spec (firstCMShiftTwo ζ π hz hp T c h₀ h₁)).2.2.2.2
  have hb₀ : b 0 = π⁻¹ • e (1,0) := hb.1
  have hb₁ : b 1 = π⁻¹ • e (1,0) + π • e (0,1) := hb.2
  have hn : π ≠ 0 := by
    intro he
    rw [he,zero_pow (by decide : 2≠0)] at hp
    rw [sub_eq_zero.mp hp.symm] at hz
    norm_num at hz
  rw [Matrix.det_transpose, Matrix.det_fin_two]
  simp only [LinearMap.toMatrix_apply, LinearEquiv.coe_coe, hb₀, hb₁, map_add, map_smul,
    Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul]
  refine Eq.trans ?_ (h l)
  field_simp
  <;> ring
#print axioms firstCMChosenDet23
end Q484.Crystal.NeroFirstCopy
