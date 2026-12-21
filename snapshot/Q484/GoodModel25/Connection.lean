import Q484.Crystal.TraceTransportDet

namespace Q484.GoodModel25

open Matrix

variable {K : Type*} [Field K] [CharZero K]

/-- The short-column connection along the interpolation parameter. -/
noncomputable def shortConnection (A α β : PowerSeries K) :
    Matrix (Fin 2) (Fin 2) (PowerSeries K) :=
  !![α, β; -(A * β) * PowerSeries.C (12 : K)⁻¹, -α]

theorem shortConnection_trace (A α β : PowerSeries K) :
    (shortConnection A α β).trace = 0 := by
  rw [Matrix.trace_fin_two]
  exact add_neg_cancel α

/-- Evaluation only needs the two products occurring in the determinant.
This avoids assuming an evaluation homomorphism on all formal series. -/
theorem shortComparison_det (A α β : PowerSeries K)
    (L : Matrix (Fin 2) (Fin 2) (PowerSeries K))
    (h : L.map PowerSeries.derivative = shortConnection A α β * L)
    (h₀ : L.map PowerSeries.constantCoeff = 1)
    (ev : PowerSeries K →+ K) (hone : ev 1 = 1)
    (hmul : ∀ i : Fin 2, ev (L 0 i * L 1 (1-i)) = ev (L 0 i) * ev (L 1 (1-i))) :
    L.det = 1 ∧ (L.map ev).det = 1 ∧ ((L.map ev)⁻¹).det = 1 := by
  have hd := Crystal.trace_transport_det_map _ L h h₀ (shortConnection_trace A α β)
  have he := congrArg ev hd
  rw [Matrix.det_fin_two, map_sub, hone] at he
  have h₁ := hmul 1
  rw [sub_self] at h₁
  have h₂ := hmul 0
  rw [sub_zero] at h₂
  rw [h₂, h₁] at he
  have hv : (L.map ev).det = 1 := by
    rw [Matrix.det_fin_two]
    exact he
  exact ⟨hd, hv, by rw [Matrix.det_nonsing_inv, hv, Ring.inverse_one]⟩

end Q484.GoodModel25

