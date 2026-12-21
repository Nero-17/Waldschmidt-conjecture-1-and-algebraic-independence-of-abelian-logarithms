import Q484.CrystalFull.JetModelFive
import Q484.CrystalFull.LegendreShiftActual

namespace Q484.Katz
open Q484.Crystal Q484.CrystalFull Polynomial WeierstrassCurve
variable {K : Type*} [CommRing K]
set_option maxHeartbeats 1600000

noncomputable def entry77Slope (v : VariableChange K) (j : Fin 5) : K :=
  jetModelCoeffs (v • legendreShiftModel 1) j - jetModelCoeffs (v • legendreShiftModel 0) j

theorem entry77LongDiff (v : VariableChange K) (c t : K) (j : Fin 5) :
    jetModelCoeffs (v • legendreShiftModel t) j - jetModelCoeffs (v • legendreShiftModel c) j =
      (t-c) * entry77Slope v j := by
  fin_cases j <;> simp [entry77Slope, jetModelCoeffs, variableChange_def, legendreShiftModel] <;> ring

theorem entry77LongSlope (v : VariableChange K) (c δ : K) :
    v.map Polynomial.C • legendreShiftModel (C c + C δ * X) =
      jetModelFive (jetModelCoeffs (v • legendreShiftModel c)) (fun j => δ * entry77Slope v j) := by
  have hc (x : K) (j : Fin 5) :
      C (jetModelCoeffs (v • legendreShiftModel x) j) =
        jetModelCoeffs (v.map Polynomial.C • legendreShiftModel (C x)) j := by
    have h (H : WeierstrassCurve K) : C (jetModelCoeffs H j) = jetModelCoeffs (H.map C) j := by
      fin_cases j <;> rfl
    have e : (legendreShiftModel x).map C = legendreShiftModel (C x) := by
      ext1 <;> simp [legendreShiftModel,WeierstrassCurve.map]
    rw [h, ← map_variableChange, e]
  have coeff (j : Fin 5) :
      jetModelCoeffs (v.map Polynomial.C • legendreShiftModel (C c + C δ * X)) j =
        C (jetModelCoeffs (v • legendreShiftModel c) j) + X * C (δ * entry77Slope v j) := by
    have hs : C (entry77Slope v j) = entry77Slope (v.map Polynomial.C) j := by
      unfold entry77Slope
      rw [map_sub,hc,hc,map_one,map_zero]
    have diff := entry77LongDiff (v.map Polynomial.C) (C c) (C c + C δ * X) j
    rw [hc,map_mul,hs]
    rw [add_sub_cancel_left] at diff
    exact sub_eq_iff_eq_add'.mp (diff.trans (by ring))
  ext1
  · exact coeff 0
  · exact coeff 1
  · exact coeff 2
  · exact coeff 3
  · exact coeff 4

#print axioms entry77LongDiff
#print axioms entry77LongSlope
end Q484.Katz
