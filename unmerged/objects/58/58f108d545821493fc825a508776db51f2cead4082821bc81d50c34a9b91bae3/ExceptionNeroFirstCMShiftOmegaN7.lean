import Q484.Crystal.TraceTransportAffineDelta

namespace Q484.Crystal
open WeierstrassCurve KaehlerDifferential
set_option maxHeartbeats 3000000

private theorem neroCMShiftOmegaUnique {A M : Type*} [CommRing A] [AddCommGroup M]
    [Module A M] {a b : A} (cop : IsCoprime a b) {w z : M}
    (hb : b • w = b • z) (ha : (-a) • w = (-a) • z) : w = z := by
  obtain ⟨r,s,h⟩ := cop
  rw [neg_smul,neg_smul,neg_inj] at ha
  calc
    w = (r*a + s*b) • w := by rw [h,one_smul]
    _ = (r*a + s*b) • z := by
      rw [add_smul,add_smul,mul_smul,mul_smul,ha,hb,mul_smul,mul_smul]
    _ = z := by rw [h,one_smul]

variable {S : Type*} [CommRing S] (W : WeierstrassCurve.Affine S) [W.IsElliptic]
local notation "ι" => algebraMap S W.CoordinateRing

theorem neroFirstCMShiftOmega (f : W.CoordinateRing →ₐ[S] W.CoordinateRing)
    (u : S) (h₁ : W.a₁ = 0)
    (hx : f (traceFrobX W) = ι u * (traceFrobX W + 1))
    (hy : f (traceFrobY W) = traceFrobY W)
    (hc : ι u * (3 * (ι u * (traceFrobX W + 1))^2 +
      2 * ι W.a₂ * (ι u * (traceFrobX W + 1)) + ι W.a₄) =
      3 * (traceFrobX W)^2 + 2 * ι W.a₂ * traceFrobX W + ι W.a₄) :
    pdPull f (traceAffineOmega W) = ι u • traceAffineOmega W := by
  have dx := congrArg (pdPull f) (trace_affine_omega_dx W)
  have dy := congrArg (pdPull f) (trace_affine_omega_dy W)
  rw [pdPull_D,hx,Derivation.leibniz,Derivation.map_algebraMap,smul_zero,
    add_zero,map_add,show D S W.CoordinateRing 1 = 0 by simpa using (D S W.CoordinateRing).map_algebraMap 1,add_zero,trace_affine_omega_dx,pdPull_smul] at dx
  rw [pdPull_D,hy,trace_affine_omega_dy,pdPull_smul] at dy
  apply neroCMShiftOmegaUnique (smooth_partials_coprime _ (trace_transport_frob_basis_affine W))
  · change (2*traceFrobY W + ι W.a₁*traceFrobX W + ι W.a₃) • pdPull f (traceAffineOmega W) = (2*traceFrobY W + ι W.a₁*traceFrobX W + ι W.a₃) • (ι u • traceAffineOmega W)
    simp only [h₁,map_zero,zero_mul,add_zero,map_add,map_mul,map_ofNat,hy,
      AlgHom.commutes] at dx ⊢
    rw [← dx,smul_comm]
  · rw [neg_sub]
    let c := 3*(traceFrobX W)^2 + 2*ι W.a₂*traceFrobX W + ι W.a₄ - ι W.a₁*traceFrobY W
    change c • pdPull f (traceAffineOmega W) = c • (ι u • traceAffineOmega W)
    unfold c
    simp only [h₁,map_zero,zero_mul,sub_zero,map_add,map_mul,map_ofNat,map_pow,
      AlgHom.commutes,hx] at dy ⊢
    have hh := congrArg (fun v : KaehlerDifferential S W.CoordinateRing => ι u • v) dy.symm
    rw [← mul_smul,hc] at hh
    rw [hh,smul_comm]

#print axioms neroFirstCMShiftOmega
end Q484.Crystal

