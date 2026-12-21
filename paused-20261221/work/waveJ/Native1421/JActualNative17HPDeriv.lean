import Mathlib
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def hpZ (g₂ : K) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  (X 1 : MvPolynomial (Fin 3) K) • (pderiv (0 : Fin 3) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)) +
    (6 * X 0 ^ 2 - C (g₂ / 2) : MvPolynomial (Fin 3) K) • (pderiv (1 : Fin 3) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K)) +
    (X 0 : MvPolynomial (Fin 3) K) • (pderiv (2 : Fin 3) : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K))

theorem hpZ_apply (g₂ : K) (P : MvPolynomial (Fin 3) K) :
    hpZ g₂ P = X 1 * pderiv 0 P + (6 * X 0 ^ 2 - C (g₂ / 2)) * pderiv 1 P +
      X 0 * pderiv 2 P := by
  rfl

theorem hpZ_X (g₂ : K) : hpZ g₂ (X 0) = X 1 := by
  rw [hpZ_apply, pderiv_X_self, pderiv_X_of_ne (show (0 : Fin 3) ≠ 1 by decide),
    pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide)]
  ring

theorem hpZ_Y (g₂ : K) : hpZ g₂ (X 1) = 6 * X 0 ^ 2 - C (g₂ / 2) := by
  rw [hpZ_apply, pderiv_X_self, pderiv_X_of_ne (show (1 : Fin 3) ≠ 0 by decide),
    pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide)]
  ring

theorem hpZ_b (g₂ : K) : hpZ g₂ (X 2) = X 0 := by
  rw [hpZ_apply, pderiv_X_self, pderiv_X_of_ne (show (2 : Fin 3) ≠ 0 by decide),
    pderiv_X_of_ne (show (2 : Fin 3) ≠ 1 by decide)]
  ring

theorem hpZ_mul (g₂ : K) (P Q : MvPolynomial (Fin 3) K) :
    hpZ g₂ (P*Q) = P * hpZ g₂ Q + Q * hpZ g₂ P := by
  simpa only [smul_eq_mul, add_comm] using (hpZ g₂).leibniz P Q

def hpXDeriv (g₂ : K) : ℕ → MvPolynomial (Fin 3) K
  | 0 => X 0
  | n+1 => hpZ g₂ (hpXDeriv g₂ n)

theorem hpXDeriv_iter (g₂ : K) (n : ℕ) :
    hpXDeriv g₂ n = (hpZ g₂ : MvPolynomial (Fin 3) K → MvPolynomial (Fin 3) K)^[n] (X 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [hpXDeriv, ih, Function.iterate_succ_apply']

theorem hpXDeriv_two (g₂ : K) : hpXDeriv g₂ 2 = 6 * X 0 ^ 2 - C (g₂ / 2) := by
  simp only [hpXDeriv,hpZ_X,hpZ_Y]

#print axioms hpXDeriv_iter
#print axioms hpXDeriv_two
#print axioms hpZ_mul
end
end Q484.Native1421
