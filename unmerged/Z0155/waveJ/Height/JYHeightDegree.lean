import Q484.Projection.ProjectiveChart

open MvPolynomial
namespace Q484.Projection.ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false

variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem jyGrading_iff (p : MvPolynomial ι K) (m : ℕ) :
    p ∈ grading ι K m ↔ p.IsHomogeneous m := Iff.rfl

theorem denominator_degree (m n : ℕ)
    (h : (X i : MvPolynomial ι K) ^ n ∈ grading ι K m) : m = n := by
  classical
  have hm := (jyGrading_iff K _ m).mp h
  have hn : ((X i : MvPolynomial ι K) ^ n).IsHomogeneous n := by
    simpa using (isHomogeneous_X K i).pow n
  have hp : (X i : MvPolynomial ι K) ^ n ≠ 0 :=
    pow_ne_zero n (X_ne_zero i)
  obtain ⟨d, hd⟩ := Finset.nonempty_iff_ne_empty.mpr
    (show ((X i : MvPolynomial ι K) ^ n).support ≠ ∅ by
      simpa using hp)
  have hc := MvPolynomial.mem_support_iff.mp hd
  first
  | exact (hm d hd).symm.trans (hn d hd)
  | exact (hm d hc).symm.trans (hn d hc)
  | exact (hm hd).symm.trans (hn hd)
  | exact (hm hc).symm.trans (hn hc)

include i in
theorem jyDenominator_one (m : ℕ)
    (h : (1 : MvPolynomial ι K) ∈ grading ι K m) : m = 0 := by
  exact denominator_degree K i m 0 (by simpa using h)

end Q484.Projection.ProjectiveChart

