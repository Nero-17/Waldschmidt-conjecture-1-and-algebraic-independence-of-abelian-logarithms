import Q484.Height.Pencil
namespace Q484.Height

theorem n21_pencil {ι R : Type*} [Fintype ι] [DecidableEq ι] [CommRing R]
    (B : Matrix ι ι R) (q : ι → R) :
    (∀ c : R, (B + c • Matrix.vecMulVec q q).det =
      B.det + c * dotProduct q (B.adjugate.mulVec q)) ∧
    ∀ s : Bool → R, (∀ c : R, s false - c * s true =
      (B + c • Matrix.vecMulVec q q).det) ↔
      s = fun i => if i then -dotProduct q (B.adjugate.mulVec q) else B.det := by
  refine ⟨pencil_det B q, ?_⟩
  intro s
  constructor
  · intro h
    have h0 := h 0
    rw [pencil_det, zero_mul, zero_mul, sub_zero, add_zero] at h0
    have h1 := h 1
    rw [pencil_det, one_mul, one_mul, h0] at h1
    funext i
    cases i
    · exact h0
    · change s true = -dotProduct q (B.adjugate.mulVec q)
      exact neg_injective (by rw [neg_neg]; exact add_left_cancel (by simpa only [sub_eq_add_neg] using h1 : B.det + -s true = B.det + dotProduct q (B.adjugate.mulVec q)))
  · rintro rfl c
    simp [pencil_det]
end Q484.Height
