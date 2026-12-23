import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
variable {K : Type} [Field K]

theorem recovery141Cond (g₂ : K) :
    pderiv (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) = 0 ∧
    pderiv (2 : Fin 3) (X 1 : MvPolynomial (Fin 3) K) = 0 ∧
    pderiv (2 : Fin 3) (X 2 : MvPolynomial (Fin 3) K) = 1 ∧
    pderiv (2 : Fin 3) (C g₂) = 0 ∧
    (∀ P, pderiv (2 : Fin 3) (hpZ g₂ P) = hpZ g₂ (pderiv 2 P)) ∧
    ∀ n, pderiv (2 : Fin 3) (hpXDeriv g₂ n) = 0 := by
  have hx : pderiv (2 : Fin 3) (X 0 : MvPolynomial (Fin 3) K) = 0 :=
    pderiv_X_of_ne (by decide)
  have hy : pderiv (2 : Fin 3) (X 1 : MvPolynomial (Fin 3) K) = 0 :=
    pderiv_X_of_ne (by decide)
  have h6 : pderiv (2 : Fin 3) (6 : MvPolynomial (Fin 3) K) = 0 := by
    rw [show (6 : MvPolynomial (Fin 3) K) = C (6 : K) by exact (map_natCast (C : K →+* MvPolynomial (Fin 3) K) 6).symm, pderiv_C]
  have commute (P : MvPolynomial (Fin 3) K) :
      pderiv (2 : Fin 3) (hpZ g₂ P) = hpZ g₂ (pderiv 2 P) := by
    simp only [hpZ_apply,map_add,map_sub,pderiv_mul,pow_two,hx,hy,h6,pderiv_C,
      zero_mul,mul_zero,add_zero,zero_add,sub_zero]
    rw [pderiv_comm 2 0,pderiv_comm 2 1]
  refine ⟨hx,hy,pderiv_X_self 2,pderiv_C,commute,?_⟩
  intro n
  induction n with
  | zero => exact hx
  | succ n ih => rw [hpXDeriv,commute,ih,map_zero]
#print axioms recovery141Cond
end Q484.Native1421
