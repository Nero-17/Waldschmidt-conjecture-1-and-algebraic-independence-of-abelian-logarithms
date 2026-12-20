import Q484.HeightFull.MarkedUnitAtlas

namespace Q484.Height.MarkedUnit

variable {G K : Type*} [AddCommGroup G] [Field K]

def markedCocycle (H : G → K) (u v : G) : K := H (u+v) / (H u * H v)

/-- The reflection formula is needed only at the three arguments of the law. -/
theorem cocycle_reflection (H X : G → K) (q u v : G) (s : K) (hs : s ≠ 0)
    (hu : H u * H (-u) = s^2 * (X q - X u))
    (hv : H v * H (-v) = s^2 * (X q - X v))
    (hw : H (u+v) * H (-(u+v)) = s^2 * (X q - X (u+v))) :
    markedCocycle H u v * markedCocycle H (-u) (-v) =
      (X q - X (u+v)) / (s^2 * (X q - X u) * (X q - X v)) := by
  unfold markedCocycle
  rw [← neg_add, div_mul_div_comm, mul_mul_mul_comm (H u) (H v), hu, hv, hw]
  rw [show s^2 * (X q - X u) * (s^2 * (X q - X v)) =
      s^2 * (s^2 * (X q - X u) * (X q - X v)) by ring]
  exact mul_div_mul_left _ _ (pow_ne_zero 2 hs)

theorem cocycle_norm_le {L : Type*} [NormedField L]
    (H X : G → L) (q u v : G) (s : L) (hs : s ≠ 0)
    (hu : H u * H (-u) = s^2 * (X q - X u))
    (hv : H v * H (-v) = s^2 * (X q - X v))
    (hw : H (u+v) * H (-(u+v)) = s^2 * (X q - X (u+v)))
    (hn : markedCocycle H (-u) (-v) ≠ 0)
    {A B : ℝ} (ha : ‖(markedCocycle H (-u) (-v))⁻¹‖ ≤ A)
    (bu : ‖(X q - X u)⁻¹‖ ≤ B) (bv : ‖(X q - X v)⁻¹‖ ≤ B)
    (bw : ‖X q - X (u+v)‖ ≤ B) :
    ‖markedCocycle H u v‖ ≤ ‖s⁻¹‖^2 * B^3 * A := by
  have he := congrArg (fun a => a * (markedCocycle H (-u) (-v))⁻¹)
    (cocycle_reflection H X q u v s hs hu hv hw)
  have hb : 0 ≤ B := (norm_nonneg _).trans bu
  rw [mul_inv_cancel_right₀ hn] at he
  rw [he, div_eq_mul_inv, mul_inv, mul_inv, ← inv_pow]
  simp only [norm_mul, norm_pow]
  calc
    _ ≤ B * (‖s⁻¹‖^2 * B * B) * A := by gcongr
    _ = _ := by ring

#print axioms cocycle_reflection
#print axioms cocycle_norm_le
end Q484.Height.MarkedUnit
