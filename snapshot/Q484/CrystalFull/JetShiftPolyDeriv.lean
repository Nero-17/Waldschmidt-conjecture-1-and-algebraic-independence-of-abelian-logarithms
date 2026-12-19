import Q484.CrystalFull.JetShiftPolynomial

namespace Q484.CrystalFull
open PowerSeries
variable {σ K : Type*} [NormedField K] [Fintype σ]

theorem jetShiftLine_derivative (a b : σ → K) (f : MvPolynomial σ K) :
    derivative (MvPolynomial.aeval (jetShiftLine a b) f) =
      ∑ i : σ, C (b i) * MvPolynomial.aeval (jetShiftLine a b) (MvPolynomial.pderiv i f) := by
  classical
  induction f using MvPolynomial.induction_on with
  | C c =>
    rw [MvPolynomial.aeval_C]
    change derivative (C c) = _
    simp [derivative_C]
  | add f g hf hg => simp only [map_add,hf,hg,mul_add,Finset.sum_add_distrib]
  | mul_X f i hf =>
    have hi : derivative (jetShiftLine a b i) = C (b i) := by
      simp [jetShiftLine,Derivation.leibniz,smul_eq_mul,derivative_C,derivative_X]
    rw [map_mul,MvPolynomial.aeval_X,Derivation.leibniz,smul_eq_mul,smul_eq_mul,hi,hf]
    simp only [Derivation.leibniz,smul_eq_mul,map_add,map_mul,MvPolynomial.aeval_X,
      mul_add,Finset.sum_add_distrib]
    congr 1
    · rw [Finset.sum_eq_single i]
      · simp [mul_comm]
      · intro j _ hj
        simp [MvPolynomial.pderiv_X,hj,Ne.symm hj]
      · simp
    · rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => mul_left_comm _ _ _

end Q484.CrystalFull
