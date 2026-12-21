import Q484.CrystalFull.JetDegree

namespace Q484.CrystalFull
open MvPolynomial
variable {I F : Type*} [Field F] [CharZero F]

def jetIntegral (I : Type*) (A : Subring F) : Subring (MvPolynomial I F) where
  carrier := {P | ∀ i, P.coeff i ∈ A}
  zero_mem' := by intro i; simp
  one_mem' := by
    classical
    intro i
    rw [coeff_one]
    split <;> simp
  add_mem' := by
    intro P Q hp hq i
    exact A.add_mem (hp i) (hq i)
  neg_mem' := by
    intro P hp i
    exact A.neg_mem (hp i)
  mul_mem' := by
    classical
    intro P Q hp hq i
    rw [MvPolynomial.coeff_mul]
    exact A.sum_mem fun t _ => A.mul_mem (hp t.1) (hq t.2)

variable (A : Subring F) (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))

omit [CharZero F] in
theorem jet_nat_mem (n : ℕ) : (n : F) ∈ A := by
  induction n with
  | zero => rw [Nat.cast_zero]; exact A.zero_mem
  | succ n ih => rw [Nat.cast_succ]; exact A.add_mem ih A.one_mem

omit [CharZero F] in
theorem jetIntegral_C {a : F} (ha : a ∈ A) : C a ∈ jetIntegral I A := by
  classical
  intro i
  rw [coeff_C]
  split
  · exact ha
  · exact A.zero_mem

omit [CharZero F] in
theorem jetIntegral_X (i : I) : X i ∈ jetIntegral I A := by
  classical
  intro d
  rw [coeff_X]
  split <;> simp

theorem jetIntegral_deriv (s : F) (h : ∀ i, C s * D (X i) ∈ jetIntegral I A)
    (P : MvPolynomial I F) (hp : P ∈ jetIntegral I A) :
    C s * D P ∈ jetIntegral I A := by
  classical
  let R := jetIntegral I A
  let good (Q : MvPolynomial I F) := Q ∈ R ∧ C s * D Q ∈ R
  have mul {Q T} (hq : good Q) (ht : good T) : good (Q*T) := by
    refine ⟨R.mul_mem hq.1 ht.1,?_⟩
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,mul_add,
      mul_left_comm (C s) Q, mul_left_comm (C s) T]
    exact R.add_mem (R.mul_mem hq.1 ht.2) (R.mul_mem ht.1 hq.2)
  have one : good 1 := by simp [good]
  have power (i : I) (n : ℕ) : good (X i ^ n) := by
    induction n with
    | zero => simpa using one
    | succ n ih =>
      rw [pow_succ]
      exact mul ih ⟨jetIntegral_X A i,h i⟩
  have prod (m : I →₀ ℕ) (t : Finset I) : good (∏ i ∈ t, X i ^ m i) := by
    induction t using Finset.induction_on with
    | empty => simpa using one
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi]
      exact mul (power _ _) ih
  have hid : eval₂Hom (C : F →+* MvPolynomial I F) X = RingHom.id _ := by
    apply ringHom_ext <;> intro i <;> simp
  rw [← RingHom.id_apply P,← hid,P.as_sum,map_sum,map_sum,Finset.mul_sum]
  apply R.sum_mem
  intro m _
  rw [eval₂Hom_monomial]
  have hc : good (C (P.coeff m)) := by
    have hz : D (C (P.coeff m)) = 0 := D.map_algebraMap (P.coeff m)
    exact ⟨jetIntegral_C A (hp m),by rw [hz,mul_zero]; exact R.zero_mem⟩
  exact (mul hc (prod m m.support)).2

theorem jetIntegral_iterate (s b : F) (h : ∀ i, C s * D (X i) ∈ jetIntegral I A)
    (P : MvPolynomial I F) (hp : C b * P ∈ jetIntegral I A) (n : ℕ) :
    C (s^n*b) * D^[n] P ∈ jetIntegral I A := by
  induction n with
  | zero => simpa using hp
  | succ n ih =>
    have hi := jetIntegral_deriv A D s h _ ih
    have hz : D (C (s^n*b)) = 0 := D.map_algebraMap _
    rw [Derivation.leibniz,hz,smul_zero,add_zero,smul_eq_mul] at hi
    rw [Function.iterate_succ_apply',pow_succ',mul_assoc,map_mul C s,mul_assoc]
    exact hi

theorem transportPolynomial_clear (u b : F) (d : ℕ)
    (h : ∀ i, C ((d : F)*u) * D (X i) ∈ jetIntegral I A)
    (P : MvPolynomial I F) (hp : C b * P ∈ jetIntegral I A) (H : ℕ) :
    C ((H.factorial : F)*d^H*b) * transportPolynomial D P u H ∈ jetIntegral I A := by
  classical
  rw [transportPolynomial,Finset.mul_sum]
  apply (jetIntegral I A).sum_mem
  intro n hn
  have le := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
  obtain ⟨q,hq⟩ := Nat.factorial_dvd_factorial le
  have hf : (H.factorial : F) = (n.factorial : F) * q := by exact_mod_cast hq
  have nz : (n.factorial : F) ≠ 0 := by exact_mod_cast Nat.factorial_ne_zero n
  have e : (H.factorial : F)*d^H*b*(u^n/(n.factorial : F)) =
      ((q : F)*d^(H-n))*(((d : F)*u)^n*b) := by
    rw [hf,mul_pow]
    have hd : (d : F)^H = (d : F)^(H-n)*(d : F)^n := by rw [← pow_add,Nat.sub_add_cancel le]
    rw [hd]
    field_simp
    <;> ring
  rw [← mul_assoc,← map_mul,e,map_mul C ((q : F)*d^(H-n)),mul_assoc]
  exact (jetIntegral I A).mul_mem
    (jetIntegral_C A (A.mul_mem (jet_nat_mem A q) (A.pow_mem (jet_nat_mem A d) _)))
    (jetIntegral_iterate A D _ b h P hp n)

end Q484.CrystalFull
