import JWAppMatrix
import JWAppCoeff

namespace Q484.JVAppMatrix
open Polynomial
variable {n : ℕ} {z : Fin n → ℂ} {δ B : ℝ}

theorem inverse_entry_separated (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i, ‖z i‖ ≤ B) (i r : Fin n) :
    ‖(V z)⁻¹ i r‖ ≤ (r.val.factorial : ℝ) * ((1 + B) / δ) ^ (n - 1) := by
  let P : Fin n → ℂ[X] := fun k =>
    juAppPolynomial Finset.univ z (fun j => if k = j then 1 else 0)
  have hd : ∀ k, (P k).natDegree < n := by
    intro k
    have h := juAppPolynomial_degree Finset.univ z
      (fun j => if k = j then 1 else 0)
    rw [Finset.card_univ, Fintype.card_fin] at h
    exact h.trans_lt (Nat.sub_lt (Nat.zero_lt_of_lt k.isLt) zero_lt_one)
  have he : ∀ k j, (P k).eval (z j) = if k = j then 1 else 0 := by
    intro k j
    exact juAppPolynomial_eval hδ (fun a _ b _ => hsep a b)
      (fun l => if k = l then 1 else 0) (Finset.mem_univ j)
  rw [inverse_entry_norm_actual hd he]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hi : P i = ∏ k ∈ (Finset.univ : Finset (Fin n)).erase i,
      (X - C (z k)) * C ((z i - z k)⁻¹) := by
    unfold P juAppPolynomial
    rw [Finset.sum_eq_single_of_mem i (Finset.mem_univ i)]
    · simp
    · intro j _ hji
      simp [Ne.symm hji]
  rw [hi]
  simpa only [Finset.card_univ, Fintype.card_fin] using
    jwAppBasisCoeff (s := Finset.univ) (z := z) hδ
      (fun a _ b _ => hsep a b) (fun a _ => hz a) (Finset.mem_univ i) r.val

theorem inverse_entry_uniform (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i, ‖z i‖ ≤ B) (i r : Fin n) :
    ‖(V z)⁻¹ i r‖ ≤ ((n - 1).factorial : ℝ) * ((1 + B) / δ) ^ (n - 1) := by
  have hB := (norm_nonneg _).trans (hz i)
  refine (inverse_entry_separated hδ hsep hz i r).trans
    (mul_le_mul_of_nonneg_right ?_ (by positivity))
  exact_mod_cast Nat.factorial_le (show r.val ≤ n - 1 by omega)

theorem inverse_row_sum (hδ : 0 < δ)
    (hsep : ∀ i j, i ≠ j → δ ≤ ‖z i - z j‖)
    (hz : ∀ i, ‖z i‖ ≤ B) (i : Fin n) :
    ∑ r, ‖(V z)⁻¹ i r‖ ≤
      n * (((n - 1).factorial : ℝ) * ((1 + B) / δ) ^ (n - 1)) := by
  simpa only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) (fun r _ => inverse_entry_uniform hδ hsep hz i r))

end Q484.JVAppMatrix
