import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def recovery147Shift (t : K) : MvPolynomial (Fin 3) K →ₐ[K] MvPolynomial (Fin 3) K :=
  aeval (fun i : Fin 3 => if i = 2 then X i + C t else X i)

theorem recovery147Shift_X (t : K) (i : Fin 3) :
    recovery147Shift t (X i) = if i = 2 then X i + C t else X i := by
  simp only [recovery147Shift, aeval_X]

theorem recovery147Shift_C (t a : K) : recovery147Shift t (C a) = C a :=
  (recovery147Shift t).commutes a

theorem recovery147Shift_z (g t : K) (P : MvPolynomial (Fin 3) K) :
    recovery147Shift t (hpZ g P) = hpZ g (recovery147Shift t P) := by
  have hc (a : K) : hpZ g (C a) = 0 := by simp [hpZ_apply]
  have hx (i : Fin 3) : recovery147Shift t (hpZ g (X i)) =
      hpZ g (recovery147Shift t (X i)) := by
    fin_cases i <;> norm_num [recovery147Shift_X,hpZ_X,hpZ_Y,hpZ_b,recovery147Shift_C,hc]
    exact map_natCast (recovery147Shift t) 6
  induction P using MvPolynomial.induction_on with
  | C a => rw [hc, map_zero, recovery147Shift_C, hc]
  | add p q ih ih' => rw [map_add, map_add, ih, ih', map_add, map_add]
  | mul_X p i ih =>
    rw [hpZ_mul, map_add, map_mul, map_mul, hx, ih, map_mul, hpZ_mul]

theorem recovery147Shift_deriv (g t : K) (n : ℕ) :
    recovery147Shift t (hpXDeriv g n) = hpXDeriv g n := by
  induction n with
  | zero => simp [hpXDeriv,recovery147Shift_X]
  | succ n ih => rw [hpXDeriv, recovery147Shift_z, ih]

theorem recovery147Shift_eval (t : K) (x : Fin 3 → K) (P : MvPolynomial (Fin 3) K) :
    eval (fun i => if i = 2 then x i + t else x i) P =
      eval x (recovery147Shift t P) := by
  induction P using MvPolynomial.induction_on with
  | C a => rw [recovery147Shift_C, eval_C, eval_C]
  | add p q ih ih' => rw [map_add, map_add, map_add, ih, ih']
  | mul_X p i ih =>
    rw [map_mul, map_mul, map_mul, ih, eval_X, recovery147Shift_X]
    split <;> simp

theorem recovery147Shift_value (g t : K) (x : Fin 3 → K) (n : ℕ) :
    eval (fun i => if i = 2 then x i + t else x i) (hpXDeriv g n) =
      eval x (hpXDeriv g n) := by
  rw [recovery147Shift_eval, recovery147Shift_deriv]
end
end Q484.Native1421
