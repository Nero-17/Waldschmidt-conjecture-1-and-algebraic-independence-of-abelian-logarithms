import Q484.CrystalFull.JetLabelAbscissaAt
import Q484.CrystalFull.JetLabelRecover
import Q484.Crystal.TraceSlopeCoordinate

namespace Q484.CrystalFull
open Q484.Crystal Q484.Height
set_option maxHeartbeats 1500000

variable {R K k : Type} [CommRing R] [Field K] [DecidableEq K] [Field k] [DecidableEq k]
    (W : WeierstrassCurve R) (i : R →+* K) (π : R →+* k)
    (localUnit : ∀ z, π z ≠ 0 → IsUnit z)
    (r : (W.map i).toAffine.Point → (W.map π).toAffine.Point)
    (hr : TracePointResidue i π (W.map i) (W.map π) r)
    {N : ℕ} (unit : IsUnit (N : R))

include localUnit hr unit in
theorem jetLabelLocalAt (Q : (W.map i).toAffine.Point) (hq : r Q ≠ 0)
    (good : 2 * affineCoords (W.map π).toAffine (r Q) true +
      π W.a₁ * affineCoords (W.map π).toAffine (r Q) false + π W.a₃ ≠ 0)
    (T : (W.map i).toAffine.Point) (hT : N • T = 0) (ht : T ≠ 0)
    (orbit : r T = 0 → ∀ j : ℕ, r (Q+j • T) = r Q) :
    ∃ a b : R, i a = affineCoords (W.map i).toAffine T false ∧
      i b = affineCoords (W.map i).toAffine T true := by
  by_cases hz : r T = 0
  · obtain ⟨u,hu⟩ := jetLabelAbscissaAt W i π localUnit r hr unit Q hq good T hT ht orbit
    obtain ⟨x,y,hx,hy,rx,ry⟩ := jetSection_coords i π _ _ r hr Q hq
    obtain ⟨a,b,ha,_,_⟩ := jetSection_coords i π _ _ r hr (Q+T) (by
      change r (Q+T) ≠ 0
      simpa only [one_smul] using (show r (Q+(1:ℕ) • T) ≠ 0 by rw [orbit hz]; exact hq))
    have nq : Q ≠ 0 := fun e => hq (by rw [e]; exact hr.origin)
    have ne := (trace_slope_coordinate (W.map i).toAffine T Q ht nq
      (fun e => hq (by rw [e,hz])) (fun e => hq (by rw [← orbit hz 1,one_smul,e,neg_add_cancel]; exact hr.origin))).symm
    have eq := jetLabelRecover (W.map i).toAffine Q T nq ht ne
    dsimp only at eq
    have hd : IsUnit (2*y + W.a₁*x + W.a₃) := by
      apply localUnit
      simpa only [map_add,map_mul,map_ofNat,rx,ry] using good
    obtain ⟨z,hz'⟩ := isUnit_iff_exists_inv.mp hd
    let w := (u-x)*(u*x+2*x^2+2*W.a₂*x+W.a₄-(u-x)*a-W.a₁*y)
    have hh : (affineCoords (W.map i).toAffine T true - i y) * i (2*y + W.a₁*x + W.a₃) =
        i w := by
      simp only [w,map_add,map_sub,map_mul,map_ofNat,map_pow,hx,hy,hu,ha]
      exact eq
    refine ⟨u,w*z+y,hu,?_⟩
    rw [map_add,map_mul,← hh,mul_assoc,← map_mul,hz',map_one,mul_one,sub_add_cancel]
  · obtain ⟨a,b,ha,hb,_⟩ := jetSection_coords i π _ _ r hr T hz
    exact ⟨a,b,ha,hb⟩

end Q484.CrystalFull

