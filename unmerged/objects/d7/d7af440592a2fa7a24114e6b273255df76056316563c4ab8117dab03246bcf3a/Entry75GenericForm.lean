import Q484.CrystalFull.TransportGenericPull
import Q484.Crystal.TraceLaurentOrigin

namespace Q484.Crystal
open KaehlerDifferential
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k) [W.IsElliptic]
local notation "U" => WeierstrassCurve.Affine.CoordinateRing W
local notation "K" => WeierstrassCurve.Affine.FunctionField W
local notation "ι" => algebraMap k K
set_option maxHeartbeats 2000000

theorem transport_generic_denom_ne :
    2 * traceGenericY W + ι W.a₁ * traceGenericX W + ι W.a₃ ≠ 0 := by
  let y := 2 * traceFrobY W + algebraMap k U W.a₁ * traceFrobX W + algebraMap k U W.a₃
  have hn : y ≠ 0 := by
    intro h
    apply one_ne_zero (α := U)
    apply trace_transport_affine_cancel W
    change y * 1 = y * 0
    rw [h, zero_mul, zero_mul]
  have e : algebraMap U K y ≠ 0 := (map_ne_zero_iff _ (IsFractionRing.injective U K)).mpr hn
  simp only [y, map_add, map_mul, map_ofNat, ← IsScalarTower.algebraMap_apply k U K] at e
  exact e

theorem transport_generic_long_form (p : k × k) :
    let ω := (2 * traceGenericY W + ι W.a₁ * traceGenericX W + ι W.a₃)⁻¹ • D k K (traceGenericX W)
    transportGenericForm W p = p.1 • ω + p.2 • ((-traceGenericX W) • ω) := by
  let f := KaehlerDifferential.map k k U K
  have dx := congrArg f (trace_affine_omega_dx W)
  unfold f at dx
  rw [KaehlerDifferential.map_D, map_smul, ← algebraMap_smul K] at dx
  simp only [map_add, map_mul, map_ofNat, ← IsScalarTower.algebraMap_apply k U K] at dx
  have h : D k K (traceGenericX W) =
      (2 * traceGenericY W + ι W.a₁ * traceGenericX W + ι W.a₃) • f (traceAffineOmega W) := dx
  dsimp only
  rw [h, inv_smul_smul₀ (transport_generic_denom_ne W)]
  unfold transportGenericForm
  rw [trace_affine_basis_vector, map_add, ← algebraMap_smul U p.1, ← algebraMap_smul U p.2,
    map_smul, map_smul, map_smul, algebraMap_smul, algebraMap_smul, ← algebraMap_smul K (-traceFrobX W),
    map_neg]
  rfl

theorem transport_generic_short_form (p : k × k) :
    let X := traceGenericX W + ι (W.b₂/12)
    let Y := traceGenericY W + (ι W.a₁ * traceGenericX W + ι W.a₃)/2
    let ω := (2 * Y)⁻¹ • D k K X
    transportGenericForm W p = (p.1 + p.2 * (W.b₂/12)) • ω + (-p.2) • (X • ω) := by
  have h : 2 * (traceGenericY W + (ι W.a₁ * traceGenericX W + ι W.a₃)/2) =
      2 * traceGenericY W + ι W.a₁ * traceGenericX W + ι W.a₃ := by
    have hn : (2 : K) ≠ 0 := by
      simpa only [map_ofNat] using (map_ne_zero_iff ι (algebraMap k K).injective).mpr (by norm_num : (2:k) ≠ 0)
    rw [mul_add, mul_div_cancel₀ _ hn, add_assoc]
  dsimp only
  rw [transport_generic_long_form, h, map_add, Derivation.map_algebraMap, add_zero]
  simp only [add_smul, algebraMap_smul, neg_smul, smul_neg, smul_add, mul_smul]
  abel

#print axioms transport_generic_short_form
end Q484.Crystal


