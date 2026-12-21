import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def hpTranslate (t : K) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval (fun i => if i = (2 : Fin 3) then X i + C t else X i)

theorem hpTranslate_X (t : K) : hpTranslate t (X 0) = X 0 := by
  simp [hpTranslate]
theorem hpTranslate_Y (t : K) : hpTranslate t (X 1) = X 1 := by
  simp [hpTranslate]
theorem hpTranslate_b (t : K) : hpTranslate t (X 2) = X 2 + C t := by
  simp [hpTranslate]
theorem hpTranslate_C (t a : K) : hpTranslate t (C a) = C a :=
  (hpTranslate t).commutes a

theorem hpTranslate_comm_X (g₂ t : K) (i : Fin 3) :
    hpTranslate t (hpZ g₂ (X i)) = hpZ g₂ (hpTranslate t (X i)) := by
  fin_cases i
  · change hpTranslate t (hpZ g₂ (X 0)) = hpZ g₂ (hpTranslate t (X 0))
    rw [hpZ_X,hpTranslate_Y,hpTranslate_X,hpZ_X]
  · change hpTranslate t (hpZ g₂ (X 1)) = hpZ g₂ (hpTranslate t (X 1))
    rw [hpZ_Y,hpTranslate_Y,hpZ_Y,map_sub,map_mul,map_pow,hpTranslate_X,hpTranslate_C,map_ofNat]
  · change hpTranslate t (hpZ g₂ (X 2)) = hpZ g₂ (hpTranslate t (X 2))
    have hc : hpZ g₂ (C t) = 0 := (hpZ g₂).map_algebraMap t
    rw [hpZ_b,hpTranslate_X,hpTranslate_b,map_add,hpZ_b,hc,add_zero]

theorem hpTranslate_comm (g₂ t : K) (P : MvPolynomial (Fin 3) K) :
    hpTranslate t (hpZ g₂ P) = hpZ g₂ (hpTranslate t P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : hpZ g₂ (C c) = 0 := (hpZ g₂).map_algebraMap c
    rw [hc,hpTranslate_C,hc,map_zero]
  | add f g ih jh => simp only [map_add,ih,jh]
  | mul_X f i ih =>
    rw [hpZ_mul,map_add,map_mul,map_mul,map_mul,hpZ_mul,ih,hpTranslate_comm_X]

theorem hpTranslate_iter (g₂ t : K) (n : ℕ) :
    hpTranslate t (hpXDeriv g₂ n) = hpXDeriv g₂ n := by
  induction n with
  | zero => exact hpTranslate_X t
  | succ n ih => rw [hpXDeriv,hpTranslate_comm,ih]

theorem hpTranslate_eval (g₂ t : K) (n : ℕ) (v : Fin 3 → K) :
    eval (fun i => if i = (2 : Fin 3) then v i + t else v i) (hpXDeriv g₂ n) =
      eval v (hpXDeriv g₂ n) := by
  have he (P : MvPolynomial (Fin 3) K) :
      eval (fun i => if i = (2 : Fin 3) then v i + t else v i) P = eval v (hpTranslate t P) := by
    induction P using MvPolynomial.induction_on with
    | C c => rw [hpTranslate_C,eval_C,eval_C]
    | add f g ih jh => simp only [map_add,ih,jh]
    | mul_X f i ih =>
      rw [map_mul,map_mul,map_mul,ih,eval_X]
      unfold hpTranslate
      rw [aeval_X]
      split <;> simp
  rw [he,hpTranslate_iter]

#print axioms hpTranslate_eval
end
end Q484.Native1421
