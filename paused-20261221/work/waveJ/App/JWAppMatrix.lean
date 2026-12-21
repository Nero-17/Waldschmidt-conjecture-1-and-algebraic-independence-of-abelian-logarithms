import JVAppMatrix
namespace Q484.JVAppMatrix
open Polynomial
variable {n : ℕ} {z : Fin n → ℂ} {P : Fin n → ℂ[X]}

theorem inverse_entry_actual (hd : ∀ i, (P i).natDegree < n)
    (he : ∀ i j, (P i).eval (z j) = if i = j then 1 else 0)
    (i r : Fin n) : (V z)⁻¹ i r = (r.val.factorial : ℂ) * (P i).coeff r.val := by
  have h : (V z)⁻¹ = U P := Matrix.inv_eq_left_inv (inverse_pair z P hd he).1
  rw [h]
  rfl

theorem inverse_entry_norm_actual (hd : ∀ i, (P i).natDegree < n)
    (he : ∀ i j, (P i).eval (z j) = if i = j then 1 else 0)
    (i r : Fin n) : ‖(V z)⁻¹ i r‖ = (r.val.factorial : ℝ) * ‖(P i).coeff r.val‖ := by
  rw [inverse_entry_actual hd he, norm_mul, Complex.norm_natCast]
end Q484.JVAppMatrix
