import Q484.Crystal.TraceTransportAffineDelta

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "ι" => algebraMap k U
set_option maxHeartbeats 1800000

theorem transport_smooth_delta :
    ∃ δ : Derivation k U U, Function.Injective δ.liftKaehlerDifferential ∧
      IsCoprime (δ (traceFrobX W)) (δ (δ (traceFrobX W))) := by
  obtain ⟨ω,δ,hx,hy,hw,hbij⟩ := trace_basis_u_differential_deriv W
  let X := traceFrobX W
  let Y := traceFrobY W
  let a := ι W.a₁ * Y - (3*X^2+2*ι W.a₂*X+ι W.a₄)
  let b := 2*Y+ι W.a₁*X+ι W.a₃
  have h : IsCoprime a b := smooth_partials_coprime _ (trace_transport_frob_basis_affine W)
  have dx : δ X = b := by
    rw [← δ.liftKaehlerDifferential_comp_D,hx,map_smul,hw,smul_eq_mul,mul_one]
  have dy : δ Y = -a := by
    rw [← δ.liftKaehlerDifferential_comp_D,hy,map_smul,hw,smul_eq_mul,mul_one]
    unfold a
    rw [neg_sub]
  have dd : δ b = 2*(-a)+ι W.a₁*b := by
    have h₂ : δ 2 = 0 := by simpa only [map_ofNat] using δ.map_algebraMap (2:k)
    change δ (2*Y+ι W.a₁*X+ι W.a₃) = _
    rw [map_add,map_add,Derivation.leibniz,Derivation.leibniz,dx,dy,h₂,
      Derivation.map_algebraMap,Derivation.map_algebraMap]
    simp only [smul_eq_mul,mul_zero,add_zero]
  refine ⟨δ,hbij.1,?_⟩
  change IsCoprime (δ X) (δ (δ X))
  rw [dx,dd]
  obtain ⟨r,s,hs⟩ := h
  have u : (2:U) * ι ((2:k)⁻¹) = 1 := by
    simpa only [map_mul,map_one,map_ofNat] using congrArg ι (mul_inv_cancel₀ (by norm_num : (2:k) ≠ 0))
  refine ⟨s+r*ι ((2:k)⁻¹)*ι W.a₁,-r*ι ((2:k)⁻¹),?_⟩
  linear_combination hs + r*a*u

end Q484.Crystal


