import Q484.QuantFull.MeasureScaling
namespace Q484.Quant
open MvPolynomial
noncomputable section
variable {ι : Type}

def native15Clear (c r : ℕ) (q : MvPolynomial ι ℤ) : MvPolynomial ι ℤ :=
  ∑ e ∈ q.support, monomial e (q.coeff e * (c : ℤ)^(r - ∑ i ∈ e.support, e i))

theorem native15Clear_coeff (c r : ℕ) (q : MvPolynomial ι ℤ) (e : ι →₀ ℕ) :
    (native15Clear c r q).coeff e = q.coeff e * (c : ℤ)^(r - ∑ i ∈ e.support, e i) := by
  classical
  by_cases he : e ∈ q.support
  · simp [native15Clear,coeff_monomial,he]
  · have hz := not_ne_iff.mp (mt mem_support_iff.mpr he)
    simp [native15Clear,coeff_monomial,he,hz]

theorem native15Clear_support {c : ℕ} (hc : 0 < c) (r : ℕ) (q : MvPolynomial ι ℤ) :
    (native15Clear c r q).support = q.support := by
  classical
  ext e
  rw [mem_support_iff, native15Clear_coeff, mem_support_iff]
  exact ⟨fun hn hz => hn (by rw [hz, zero_mul]),
    fun hn => mul_ne_zero hn (pow_ne_zero _ (by exact_mod_cast hc.ne'))⟩

theorem native15Clear_degree {c : ℕ} (hc : 0 < c) (r : ℕ) (q : MvPolynomial ι ℤ) :
    (native15Clear c r q).totalDegree = q.totalDegree := by
  unfold totalDegree
  rw [native15Clear_support hc]

theorem native15Clear_nonzero {c : ℕ} (hc : 0 < c) (r : ℕ)
    {q : MvPolynomial ι ℤ} (hq : q ≠ 0) : native15Clear c r q ≠ 0 := by
  intro hz
  apply hq
  ext e
  have he := native15Clear_coeff c r q e
  rw [hz,MvPolynomial.coeff_zero] at he
  rw [MvPolynomial.coeff_zero]
  exact (mul_eq_zero.mp he.symm).resolve_right (pow_ne_zero _ (by exact_mod_cast hc.ne'))

theorem native15Clear_comp (c b r : ℕ) (q : MvPolynomial ι ℤ) :
    native15Clear b r (native15Clear c r q) = native15Clear (c*b) r q := by
  ext e
  rw [native15Clear_coeff, native15Clear_coeff, native15Clear_coeff, Nat.cast_mul, mul_pow, mul_assoc]

#print axioms native15Clear_comp
#print axioms native15Clear_degree
#print axioms native15Clear_nonzero
end
end Q484.Quant
