import Q484.CrystalFull.LegendreShiftCurve

namespace Q484.Crystal
noncomputable section
variable {K : Type*} [Field K] [CharZero K]

def legendreShiftC (e : K) : Matrix (Fin 2) (Fin 2) K := !![1,0;e,1]

theorem legendreShiftR_det (t : K) : (legendreShiftR t).det = 1 := by
  simp [legendreShiftR, Matrix.det_fin_two]

theorem legendreShiftC_det (e : K) : (legendreShiftC e).det = 1 := by
  simp [legendreShiftC, Matrix.det_fin_two]

theorem legendreShiftF_initial (t₀ : K) : legendreShiftF t₀ t₀ 1 = 1 := by
  rw [legendreShiftF, Matrix.inv_one, mul_one, legendreShiftR_mul_inv]

theorem legendreShiftFC_initial (t₀ e : K) :
    legendreShiftF t₀ t₀ 1 * legendreShiftC e = !![1,0;e,1] := by
  rw [legendreShiftF_initial, one_mul, legendreShiftC]

theorem legendreShift_transport_det (t₀ t : K) (F B : Matrix (Fin 2) (Fin 2) K)
    (transport : F * legendreShiftR t₀ * B = legendreShiftR t)
    (hB : B.det = 1) : F.det = 1 := by
  simpa only [Matrix.det_mul, legendreShiftR_det, hB, mul_one] using
    congrArg Matrix.det transport

theorem legendreShiftF_det (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K)
    (hB : B.det = 1) : (legendreShiftF t₀ t B).det = 1 :=
  legendreShift_transport_det t₀ t _ B
    (legendreShiftF_transport t₀ t B (by rw [hB]; exact isUnit_one)) hB

theorem legendreShiftFC_det (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K)
    (e : K) (hB : B.det = 1) : (legendreShiftF t₀ t B * legendreShiftC e).det = 1 := by
  rw [Matrix.det_mul, legendreShiftF_det t₀ t B hB, legendreShiftC_det, mul_one]

theorem legendreShift_wronskian (t₀ t : K) (B : Matrix (Fin 2) (Fin 2) K)
    (e : K) (hB : B.det = 1) (f g df dg : K)
    (h : !![f,g;df,dg] = legendreShiftF t₀ t B * legendreShiftC e) :
    f * dg - g * df = 1 := by
  have hd := legendreShiftFC_det t₀ t B e hB
  rw [← h, Matrix.det_fin_two] at hd
  exact hd

#print axioms legendreShiftFC_initial
#print axioms legendreShiftFC_det
#print axioms legendreShift_wronskian
end
end Q484.Crystal
