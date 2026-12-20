import Q484.SignedFull.DirectPsiInverse

namespace Q484.Signed.Direct
open MvPolynomial
variable {V R : Type} [CommRing R]

theorem psiInverse_equation (i : V) (Z : PowerSeries (MvPolynomial V R)) :
    let T : PowerSeries (MvPolynomial V R) := PowerSeries.C (X i) * PowerSeries.X
    psiInverse i Z * (T * Z - 1) = T := by
  intro T
  ext h
  let G := ∑ n ∈ Finset.range h, -(PowerSeries.C ((X i)^(n+1)) *
    (PowerSeries.X^(n+1) * Z^n))
  have hg : G = -T * ∑ n ∈ Finset.range h, (T*Z)^n := by
    unfold G T
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    rw [map_pow,mul_pow,mul_pow,pow_succ,pow_succ]
    ring
  have same : PowerSeries.coeff h (psiInverse i Z * (T * Z - 1)) =
      PowerSeries.coeff h (G * (T * Z - 1)) := by
    rw [PowerSeries.coeff_mul,PowerSeries.coeff_mul]
    refine Finset.sum_congr rfl fun j hj => ?_
    have he : j.1+j.2=h := by simpa using hj
    rw [psiInverse_cut i Z j.1 h (by omega)]
  rw [same,hg,mul_assoc,geom_sum_mul]
  have eq : -T * ((T * Z)^h - 1) = T -
      PowerSeries.X^(h+1) * (PowerSeries.C ((X i)^(h+1)) * Z^h) := by
    unfold T
    rw [map_pow,mul_pow,mul_pow,pow_succ,pow_succ]
    ring
  rw [eq,map_sub,PowerSeries.coeff_X_pow_mul',if_neg (by omega),sub_zero]

#print axioms psiInverse_equation
end Q484.Signed.Direct
