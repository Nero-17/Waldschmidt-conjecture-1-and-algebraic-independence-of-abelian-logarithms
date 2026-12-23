import Mathlib
namespace Q484.N15
open MvPolynomial
variable {σ : Type*}

noncomputable def clearMarked (c r : ℕ) (f : MvPolynomial σ ℤ) : MvPolynomial σ ℤ :=
  ∑ m ∈ f.support, monomial m (f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)))

theorem clearMarked_coeff (c r : ℕ) (f : MvPolynomial σ ℤ) (m : σ →₀ ℕ) :
    (clearMarked c r f).coeff m = f.coeff m * (c : ℤ) ^ (r - m.sum (fun _ n => n)) := by
  classical
  unfold clearMarked
  rw [coeff_sum]
  by_cases hm : m ∈ f.support
  · simp only [coeff_monomial, Finset.sum_ite_eq', if_pos hm]
  · have hz := notMem_support_iff.mp hm
    simp [coeff_monomial, hm, hz]

theorem clearMarked_preserves {c r : ℕ} (hc : 0 < c) (f : MvPolynomial σ ℤ)
    (hf : f ≠ 0) (hr : f.totalDegree ≤ r) :
    (clearMarked c r f).support = f.support ∧ clearMarked c r f ≠ 0 ∧
    (clearMarked c r f).totalDegree = f.totalDegree ∧ (clearMarked c r f).totalDegree ≤ r := by
  classical
  have hn : (c : ℤ) ≠ 0 := by positivity
  have hs : (clearMarked c r f).support = f.support := by
    ext m
    simp only [mem_support_iff, clearMarked_coeff, mul_ne_zero_iff]
    exact ⟨And.left, fun h => ⟨h, pow_ne_zero _ hn⟩⟩
  have hd : (clearMarked c r f).totalDegree = f.totalDegree := by
    rw [totalDegree_eq, totalDegree_eq f, hs]
  refine ⟨hs, ?_, hd, hd.trans_le hr⟩
  intro hz
  apply hf
  ext m
  have hm := clearMarked_coeff c r f m
  rw [hz] at hm
  change (0 : ℤ) = _ at hm
  change f.coeff m = 0
  exact (mul_eq_zero.mp hm.symm).resolve_right (pow_ne_zero _ hn)

#print axioms clearMarked_preserves
end Q484.N15
