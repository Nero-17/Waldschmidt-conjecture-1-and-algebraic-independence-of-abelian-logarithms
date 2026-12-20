import Q484.Katz.Entry77CutField
import Q484.CrystalFull.JetHeightField
import Q484.CrystalFull.JetHeightLog
namespace Q484.Katz
open PowerSeries NumberField Q484.CrystalFull
set_option maxHeartbeats 2000000
variable {F K : Type*} [Field F] [NumberField F] [NormedField K] [CharZero K]

private theorem cutCoeff (p : Polynomial K) (n : ℕ) :
    coeff n (Polynomial.aeval (X : PowerSeries K) p) = p.coeff n := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => rw [map_add,map_add,hp,hq,Polynomial.coeff_add]
  | monomial m a =>
    rw [← Polynomial.C_mul_X_pow_eq_monomial,map_mul,Polynomial.aeval_C,map_pow,Polynomial.aeval_X]
    change coeff n (C a * X^m) = _
    by_cases e : m = n <;> simp [coeff_C_mul,coeff_X_pow,Polynomial.coeff_C_mul,e,Ne.symm]

private theorem cutRaise (S : Subring K) (x : K) {m n : ℕ} (h : m ∣ n)
    (hx : (m:K)*x ∈ S) : (n:K)*x ∈ S := by
  obtain ⟨b,rfl⟩ := h
  rw [Nat.cast_mul,mul_comm (m:K),mul_assoc]
  exact S.mul_mem (jet_nat_mem S _) hx

theorem entry77CutDenAux (S : Subring K) (d : ℕ)
    (L P : Matrix (Fin 2) (Fin 2) (PowerSeries K)) (Q : PowerSeries K)
    (hL : L.map constantCoeff = 1) (hQ : coeff 0 Q = 0)
    (hd : ∀ m, (d:K)*coeff m Q ∈ S)
    (hp : ∀ i l m, (d:K)*coeff m (P i l) ∈ S)
    (ode : ∀ i j, derivative (L i j) =
      (∑ l, P i l * L l j) + Q * derivative (L i j)) (n : ℕ) (i j : Fin 2) :
    ((n.factorial*d^n : ℕ):K)*coeff n (L i j) ∈ S := by
  induction n using Nat.strong_induction_on generalizing i j with
  | ind n ih =>
    cases n with
    | zero =>
      have e : constantCoeff (L i j) = (1 : Matrix (Fin 2) (Fin 2) K) i j :=
        congrArg (fun M : Matrix (Fin 2) (Fin 2) K => M i j) hL
      simp only [coeff_zero_eq_constantCoeff,e,Matrix.one_apply,Nat.factorial_zero,pow_zero,
        mul_one,Nat.cast_one,one_mul]
      split <;> simp
    | succ n =>
      have step (m : ℕ) (hm : m ≤ n) (l : Fin 2) (z : K) (hz : (d:K)*z ∈ S) :
          ((n.factorial*d^(n+1) : ℕ):K)*(z*coeff m (L l j)) ∈ S := by
        have hh := cutRaise S _ (Nat.mul_dvd_mul (Nat.factorial_dvd_factorial hm)
          (pow_dvd_pow d hm)) (ih m (by omega) l j)
        rw [pow_succ,← mul_assoc n.factorial,Nat.cast_mul]
        rw [show ((n.factorial*d^n:ℕ):K) * d * (z * coeff m (L l j)) =
          (d*z)*(((n.factorial*d^n:ℕ):K)*coeff m (L l j)) by ring]
        exact S.mul_mem hz hh
      have eq := congrArg (coeff n) (ode i j)
      rw [coeff_derivative,map_add,map_sum,coeff_mul] at eq
      rw [Nat.factorial_succ,mul_assoc (n+1),Nat.cast_mul,Nat.cast_succ,
        mul_comm ((n:K)+1),mul_assoc,mul_comm ((n:K)+1),eq,mul_add,Finset.mul_sum,Finset.mul_sum]
      apply S.add_mem
      · apply S.sum_mem
        intro l _
        rw [coeff_mul,Finset.mul_sum]
        apply S.sum_mem
        intro t ht
        have he : t.1+t.2=n := by simpa using ht
        exact step t.2 (by omega) l _ (hp i l t.1)
      · apply S.sum_mem
        intro t ht
        have he : t.1+t.2=n := by simpa using ht
        by_cases h : t.1 = 0
        · simp [h,hQ]
        rw [coeff_derivative,← mul_assoc (coeff t.1 Q),← mul_assoc]
        exact S.mul_mem (step (t.2+1) (by omega) i _ (hd t.1))
          (S.add_mem (jet_nat_mem S _) S.one_mem)

#print axioms entry77CutDenAux
end Q484.Katz
