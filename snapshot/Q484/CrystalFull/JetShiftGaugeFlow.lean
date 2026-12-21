import Q484.CrystalFull.JetShiftInit

namespace Q484.CrystalFull
open Q484.Crystal PowerSeries Matrix
variable {σ K : Type*} [NormedField K]

noncomputable def jetShiftLongConnection (c α β k : PowerSeries K) :=
  !![α-β*c, β; derivative c+2*α*c-β*c^2-k, -α+β*c]

theorem jetShiftGauge_flow (P : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (c α β k : PowerSeries K)
    (h : P.map derivative = jetShiftLongConnection c α β k * P) :
    (traceGauge (-c) * P).map derivative = !![α,β;-k,-α] * (traceGauge (-c) * P) := by
  have e (i j : Fin 2) : derivative (P i j) =
      jetShiftLongConnection c α β k i 0 * P 0 j +
      jetShiftLongConnection c α β k i 1 * P 1 j := by
    change (P.map derivative) i j = _
    rw [h,Matrix.mul_apply,Fin.sum_univ_two]
  ext i j : 1
  simp only [Matrix.map_apply,Matrix.mul_apply,Fin.sum_univ_two]
  fin_cases i <;> simp [traceGauge,
    Derivation.leibniz,e,jetShiftLongConnection] <;> ring

theorem jetShiftRight_flow (P M : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (B : Matrix (Fin 2) (Fin 2) K)
    (h : P.map derivative = M * P) :
    (P * B.map C).map derivative = M * (P * B.map C) := by
  rw [← Matrix.mul_assoc,← h]
  ext i j : 1
  simp [Matrix.mul_apply,Fin.sum_univ_two,Derivation.leibniz,mul_comm]

theorem jetShiftShort_flow (P R : Matrix (Fin 2) (Fin 2) (MvPowerSeries σ K))
    [Fintype σ] (a b : σ → K) (c α β k : PowerSeries K)
    (h : (jetShiftMatrix P a b).map derivative =
      jetShiftLongConnection c α β k * jetShiftMatrix P a b) :
    (jetShiftShort P R a b c).map derivative = !![α,β;-k,-α] * jetShiftShort P R a b c :=
  jetShiftRight_flow _ _ _ (jetShiftGauge_flow _ c α β k h)

end Q484.CrystalFull
