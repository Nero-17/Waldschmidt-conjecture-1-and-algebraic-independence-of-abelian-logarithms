import JActualNative17HPDeriv
namespace Q484.Native1421
open MvPolynomial
noncomputable section
variable {K : Type} [Field K]

def hpT : Derivation K (MvPolynomial (Fin 3) K) (MvPolynomial (Fin 3) K) :=
  pderiv 2

theorem hpT_X : hpT (K:=K) (X 0) = 0 :=
  pderiv_X_of_ne (show (0 : Fin 3) ≠ 2 by decide)

theorem hpT_Y : hpT (K:=K) (X 1) = 0 :=
  pderiv_X_of_ne (show (1 : Fin 3) ≠ 2 by decide)

theorem hpT_b : hpT (K:=K) (X 2) = 1 := by
  unfold hpT
  rw [pderiv_X_self]

theorem hpT_C (a : K) : hpT (C a) = 0 :=
  (hpT (K:=K)).map_algebraMap a

theorem hpT_mul (P Q : MvPolynomial (Fin 3) K) :
    hpT (P*Q) = P * hpT Q + Q * hpT P := by
  simpa only [smul_eq_mul, add_comm] using (hpT (K:=K)).leibniz P Q

theorem hpT_comm_X (g₂ : K) (i : Fin 3) :
    hpT (hpZ g₂ (X i)) = hpZ g₂ (hpT (X i)) := by
  fin_cases i
  · change hpT (hpZ g₂ (X 0)) = hpZ g₂ (hpT (X 0))
    rw [hpZ_X,hpT_Y,hpT_X,map_zero]
  · change hpT (hpZ g₂ (X 1)) = hpZ g₂ (hpT (X 1))
    have hs : hpT (K:=K) 6 = 0 := by simpa only [map_ofNat] using (hpT_C (6 : K))
    rw [hpZ_Y,hpT_Y,map_zero,map_sub,hpT_C,hpT_mul,hs,pow_two,hpT_mul,hpT_X]
    ring
  · change hpT (hpZ g₂ (X 2)) = hpZ g₂ (hpT (X 2))
    rw [hpZ_b,hpT_X,hpT_b]
    have h1 : hpZ g₂ (C (1 : K)) = 0 := (hpZ g₂).map_algebraMap 1
    simpa using h1.symm

theorem hpT_comm (g₂ : K) (P : MvPolynomial (Fin 3) K) :
    hpT (hpZ g₂ P) = hpZ g₂ (hpT P) := by
  induction P using MvPolynomial.induction_on with
  | C c =>
    have hc : hpZ g₂ (C c) = 0 := (hpZ g₂).map_algebraMap c
    rw [hc,hpT_C,map_zero,map_zero]
  | add f g ih jh => simp only [map_add,ih,jh]
  | mul_X f i ih =>
    rw [hpZ_mul,map_add,hpT_mul,hpT_mul,hpT_mul,map_add,hpZ_mul,hpZ_mul,ih,hpT_comm_X]
    ring

theorem hpT_hpXDeriv (g₂ : K) (n : ℕ) : hpT (hpXDeriv g₂ n) = 0 := by
  induction n with
  | zero => exact hpT_X
  | succ n ih => rw [hpXDeriv,hpT_comm,ih,map_zero]

#print axioms hpT_hpXDeriv
end
end Q484.Native1421
