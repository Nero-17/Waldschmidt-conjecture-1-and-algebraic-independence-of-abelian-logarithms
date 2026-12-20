import Q484.JointCrystal.Entry75ShortChord
import Q484.Crystal.TraceTransportFrobBasis
import Q484.Crystal.TraceLaurentOrigin

namespace Q484.JointCrystal
open Q484.Crystal
variable {k : Type*} [Field k] [CharZero k] (W : WeierstrassCurve.Affine k)
local notation "K" => WeierstrassCurve.Affine.FunctionField W
local notation "ι" => algebraMap k K
local instance : CharZero K := charZero_of_injective_algebraMap (algebraMap k K).injective
set_option maxHeartbeats 1800000

theorem entry75ShortMappedEquation :
    let X := traceGenericX W + ι (W.b₂/12)
    let Y := traceGenericY W + (ι W.a₁ * traceGenericX W + ι W.a₃)/2
    Y^2 = X^3 + ι (-W.c₄/48)*X + ι (-W.c₆/864) := by
  have h : (W.map ι).toAffine.Equation (traceGenericX W) (traceGenericY W) := by
    have e := (trace_transport_frob_basis_affine W).map (algebraMap W.CoordinateRing K)
    rw [WeierstrassCurve.Affine.equation_iff] at e ⊢
    simp only [WeierstrassCurve.Affine.map, WeierstrassCurve.map,
      ← IsScalarTower.algebraMap_apply k W.CoordinateRing K] at e ⊢
    exact e
  simpa only [WeierstrassCurve.Affine.map, WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_c₄, WeierstrassCurve.map_c₆, WeierstrassCurve.map_a₁,
    WeierstrassCurve.map_a₃, map_div₀, map_neg, map_ofNat] using
    entry75ShortEquation (W.map ι).toAffine _ _ h

theorem entry75ShortMapped (f g : K →ₐ[k] K) (s : ℤ) (hs : s = 1 ∨ s = -1)
    (hne : f (traceGenericX W) ≠ traceGenericX W)
    (hc : let E := (W.map ι).toAffine
          let x := traceGenericX W
          let y := traceGenericY W
          let q := if s = 1 then E.negY x y else y
          let m := (f y - q)/(f x - x)
          g x = E.addX (f x) x m ∧ g y = E.addY (f x) x (f y) m) :
    let X := traceGenericX W + ι (W.b₂/12)
    let Y := traceGenericY W + (ι W.a₁ * traceGenericX W + ι W.a₃)/2
    Y^2 = X^3 + ι (-W.c₄/48)*X + ι (-W.c₆/864) ∧ f X ≠ X ∧
    g X = (((-(s:K)*Y)-f Y)/(X-f X))^2-f X-X ∧
    g Y = -(f Y)-(((-(s:K)*Y)-f Y)/(X-f X))*(g X-f X) := by
  let E := (W.map ι).toAffine
  let x := traceGenericX W
  let y := traceGenericY W
  let q := if s = 1 then E.negY x y else y
  have eq : q + (E.a₁*x + E.a₃)/2 = -(s:K)*(y + (E.a₁*x + E.a₃)/2) := by
    rcases hs with rfl | rfl <;> norm_num [q,WeierstrassCurve.Affine.negY] <;> ring
  have h := entry75ShortChord E (f x) (f y) x q (g x) (g y) hne hc.1 hc.2
  dsimp only at h ⊢
  rw [eq] at h
  refine ⟨entry75ShortMappedEquation W, ?_, ?_⟩
  · simpa only [map_add, AlgHom.commutes, ne_eq, add_left_inj] using hne
  simp only [map_add, map_div₀, map_mul, map_ofNat, AlgHom.commutes]
  simpa only [x,y,E,WeierstrassCurve.Affine.map,WeierstrassCurve.map_b₂,
    WeierstrassCurve.map_a₁,WeierstrassCurve.map_a₃, map_div₀,map_ofNat] using h

#print axioms entry75ShortMapped
end Q484.JointCrystal

