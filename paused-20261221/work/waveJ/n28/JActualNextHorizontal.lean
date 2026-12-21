import JResumeN28Center

namespace Q484.N28
variable {K : Type*} [NormedField K] [CharZero K]

theorem horizontal_frame_identification {a z e : K}
    {f df g dg u du v dv : ℕ → K}
    (ha : a ≠ 0) (hb : a ≠ 1)
    (hf : LegendreTaylor a f df) (hg : LegendreTaylor a g dg)
    (hu : LegendreTaylor a u du) (hv : LegendreTaylor a v dv)
    (hf0 : f 0 = u 0) (hdf0 : df 0 = du 0)
    (hg0 : g 0 = v 0) (hdg0 : dg 0 = dv 0)
    (Ra Rz B : Matrix (Fin 2) (Fin 2) K) (hB : IsUnit B.det) (hRa : IsUnit Ra.det)
    (h : localFrame a z u du v dv * !![1, 0; -e, 1] * Ra * B = Rz) :
    localFrame a z f df g dg = Rz * B⁻¹ * Ra⁻¹ * !![1, 0; e, 1] := by
  obtain ⟨rfl,rfl⟩ := legendreTaylor_unique ha hb hf hu hf0 hdf0
  obtain ⟨rfl,rfl⟩ := legendreTaylor_unique ha hb hg hv hg0 hdg0
  have hs : (!![1, 0; -e, 1] : Matrix (Fin 2) (Fin 2) K) *
      !![1, 0; e, 1] = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [Matrix.mul_apply, Fin.sum_univ_two, Matrix.one_apply]
  rw [← h, mul_assoc _ B B⁻¹, Matrix.mul_nonsing_inv B hB, mul_one,
    mul_assoc _ Ra Ra⁻¹, Matrix.mul_nonsing_inv Ra hRa, mul_one,
    mul_assoc, hs, mul_one]

end Q484.N28
