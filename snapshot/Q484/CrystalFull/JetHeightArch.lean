import Q484.CrystalFull.JetDegree
import Q484.Readout.FlowMass

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth Q484.Readout
variable {I F : Type*} [Fintype I] [Field F] [CharZero F]
    (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))

private theorem jet_deriv_sum (P : MvPolynomial I F) :
    D P = ∑ j, D (X j) * pderiv j P := by
  classical
  induction P using MvPolynomial.induction_on with
  | C a =>
    have hz : D (C a) = 0 := D.map_algebraMap a
    simp [hz]
  | add P Q h k => simp only [map_add,h,k,mul_add,Finset.sum_add_distrib]
  | mul_X P i h =>
    rw [Derivation.leibniz,smul_eq_mul,smul_eq_mul,h]
    simp only [Derivation.leibniz,smul_eq_mul,mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        simp [pderiv_X, hj, Ne.symm hj]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

set_option maxHeartbeats 900000 in
theorem transportPolynomial_arch_bound (φ : F →+* ℂ) (P : MvPolynomial I F)
    (u : F) (H k : ℕ) {A : ℝ} (ha : 0 ≤ A)
    (hk : ∀ i, (D (X i)).totalDegree ≤ 1+k)
    (h : ∀ i, simplexMass (MvPolynomial.map φ (D (X i))) ≤ A) :
    simplexMass (MvPolynomial.map φ (transportPolynomial D P u H)) ≤
      ((H : ℝ)+1) * (max 1 (‖φ u‖ * ((Fintype.card I : ℝ)*A*
        ((P.totalDegree + H*k : ℕ) : ℝ))))^H * simplexMass (MvPolynomial.map φ P) := by
  classical
  let L : ℝ := (Fintype.card I : ℝ)*A*((P.totalDegree+H*k : ℕ) : ℝ)
  have hl : 0 ≤ L := by unfold L; positivity
  have it (n : ℕ) (hn : n ≤ H) :
      (D^[n] P).totalDegree ≤ P.totalDegree + n*k ∧
      simplexMass (MvPolynomial.map φ (D^[n] P)) ≤ L^n * simplexMass (MvPolynomial.map φ P) := by
    induction n with
    | zero => simp
    | succ n ih =>
      obtain ⟨hd,hm⟩ := ih (by omega)
      rw [Function.iterate_succ_apply']
      constructor
      · exact (horizontal_degree D hk _).trans
          (by rw [Nat.succ_mul,← Nat.add_assoc]; exact Nat.add_le_add_right hd _)
      · rw [jet_deriv_sum D (D^[n] P),pow_succ',mul_assoc]
        refine (flowMass_step φ (fun i => D (X i)) ha h (D^[n] P)).trans ?_
        have hdeg : (D^[n] P).totalDegree ≤ P.totalDegree+H*k :=
          hd.trans (Nat.add_le_add_left (Nat.mul_le_mul_right k (by omega : n ≤ H)) _)
        exact mul_le_mul (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr hdeg) (by positivity))
          hm (simplexMass_nonneg _) hl
  rw [transportPolynomial,map_sum, mul_assoc]
  apply (simplexMass_sum _ _).trans
  let B := max 1 (‖φ u‖*L)
  have hb : 1 ≤ B := le_max_left _ _
  calc
    _ ≤ ∑ _n ∈ Finset.range (H+1), B^H*simplexMass (MvPolynomial.map φ P) := by
      refine Finset.sum_le_sum fun n hn => ?_
      have le := Nat.le_of_lt_succ (Finset.mem_range.mp hn)
      rw [map_mul,map_C,map_div₀,map_pow,map_natCast]
      have hf : (1 : ℝ) ≤ n.factorial := by exact_mod_cast Nat.factorial_pos n
      have hs : ‖(φ u)^n / (n.factorial : ℂ)‖ ≤ ‖φ u‖^n := by
        rw [norm_div,norm_pow,Complex.norm_natCast]
        exact div_le_self (by positivity) hf
      refine (simplexMass_mul _ _).trans
        ((mul_le_mul ((simplexMass_C _).trans hs) (it n le).2
          (simplexMass_nonneg _) (by positivity)).trans ?_)
      rw [← mul_assoc,← mul_pow]
      exact mul_le_mul_of_nonneg_right
        ((pow_le_pow_left₀ (by positivity) (le_max_right 1 _) n).trans
          (pow_le_pow_right₀ hb le)) (simplexMass_nonneg _)
    _ = _ := by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, Nat.cast_add, Nat.cast_one]

end Q484.CrystalFull
