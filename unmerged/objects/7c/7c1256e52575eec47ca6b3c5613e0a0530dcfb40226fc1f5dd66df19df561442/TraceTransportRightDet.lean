import Q484.Crystal.TraceTransportDet

namespace Q484.Crystal

theorem trace_transport_adj_neg {A : Type*} [CommRing A]
    (M : Matrix (Fin 2) (Fin 2) A) (hM : M.trace = 0) : (-M).adjugate = M := by
  rw [Matrix.trace_fin_two] at hM
  ext i j
  fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two] <;>
    linear_combination -hM

theorem trace_transport_adj_deriv {k A : Type*} [CommRing k] [CommRing A] [Algebra k A]
    (D : Derivation k A A) (M R : Matrix (Fin 2) (Fin 2) A)
    (hR : R.map D = -(R * M)) (hM : M.trace = 0) :
    R.adjugate.map D = M * R.adjugate := by
  have h : R.adjugate.map D = (R.map D).adjugate := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [Matrix.adjugate_fin_two]
  rw [h,hR,← mul_neg,Matrix.adjugate_mul_distrib,trace_transport_adj_neg M hM]

theorem trace_transport_right_det {σ K : Type*} [Field K] [CharZero K]
    (M : σ → Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    (hR : ∀ a, R.map (MvPowerSeries.pderiv a) = -(R * M a))
    (h0 : R.map MvPowerSeries.constantCoeff = 1)
    (hM : ∀ a, (M a).trace = 0) :
    R.det = 1 ∧ R * R.adjugate = 1 ∧ R.adjugate * R = 1 ∧
      (∀ a, R.adjugate.map (MvPowerSeries.pderiv a) = M a * R.adjugate) ∧
      R.adjugate.map MvPowerSeries.constantCoeff = 1 := by
  have hp (a : σ) : R.adjugate.map (MvPowerSeries.pderiv a) = M a * R.adjugate :=
    trace_transport_adj_deriv (MvPowerSeries.pderiv a) (M a) R (hR a) (hM a)
  have hc : R.adjugate.map MvPowerSeries.constantCoeff = 1 := by
    calc
      _ = (R.map MvPowerSeries.constantCoeff).adjugate :=
        MvPowerSeries.constantCoeff.map_adjugate R
      _ = 1 := by rw [h0,Matrix.adjugate_one]
  have hd : R.det = 1 := by
    simpa [Matrix.det_adjugate] using trace_transport_det_mv M R.adjugate hp hc hM
  exact ⟨hd,by rw [Matrix.mul_adjugate,hd,one_smul],
    by rw [Matrix.adjugate_mul,hd,one_smul],hp,hc⟩

end Q484.Crystal
