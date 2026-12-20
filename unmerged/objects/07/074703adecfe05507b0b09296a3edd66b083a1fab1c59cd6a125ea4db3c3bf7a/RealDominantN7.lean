import Q484.Crystal.ExceptionDeuringTargetRangeN7

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull
set_option maxHeartbeats 1800000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency true
variable {R K : Type} [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
variable (W Z : WeierstrassCurve.Affine R)
local notation "M" => WeierstrassCurve.Affine.FunctionField (W.map (algebraMap R K))
local notation "N" => WeierstrassCurve.Affine.FunctionField (Z.map (algebraMap R K))

theorem firstDeuringRealDominantN7
    (hy₂ : traceGenericY (Z.map (algebraMap R K)) ≠ 0) (m : N →ₐ[K] M)
    {U : Type} [CommRing U] [Algebra R U]
    (a : Z.CoordinateRing →ₐ[R] U) (j : U →ₐ[R] M)
    (ha : ∀ x, j (a x) = m (algebraMap (Z.map (algebraMap R K)).CoordinateRing N
      ((traceCurveExtension Z K).affine x))) :
    Function.Injective a := by
  obtain ⟨i₂,_,_,hi₂,_,_,_,_,hx₂,hy₂',_,_,_,_⟩ :=
    transport_integral_full_range (K:=K) Z (fun _ => rfl) hy₂
  have read₂ := transport_integral_maps_read (F:=K) Z (fun _ => rfl) i₂ hx₂ hy₂'
  intro x y h
  apply hi₂
  apply m.injective
  change m (i₂ x) = m (i₂ y)
  rw [read₂ x, read₂ y, ← ha x, ← ha y, h]

#print axioms firstDeuringRealDominantN7
end Q484.Crystal.NeroFirstCopy
