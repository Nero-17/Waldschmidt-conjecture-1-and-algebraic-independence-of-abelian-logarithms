import Q484.HeightFull.ChosenPsiJet
import Q484.HeightGrid.SeriesInverseJet

namespace Q484.Signed.Direct
open MvPolynomial Q484.HeightGrid
noncomputable section
variable {V R : Type} [CommRing R]

def psiInverse (i : V) (Z : PowerSeries (MvPolynomial V R)) :
    PowerSeries (MvPolynomial V R) :=
  PowerSeries.mk fun h => ∑ n ∈ Finset.range h,
    -((X i)^(n+1) * PowerSeries.coeff (h-(n+1)) (Z^n))

theorem psiInverse_pow_homogeneous (Z : PowerSeries (MvPolynomial V R))
    (hz : ∀ h, (PowerSeries.coeff h Z).IsHomogeneous h) (n h : ℕ) :
    (PowerSeries.coeff h (Z^n)).IsHomogeneous h := by
  induction n generalizing h with
  | zero =>
    rw [pow_zero,PowerSeries.coeff_one]
    split
    · next he => subst h; exact isHomogeneous_one _ _
    · exact isHomogeneous_zero _ _ _
  | succ n ih =>
    rw [pow_succ,PowerSeries.coeff_mul]
    apply IsHomogeneous.sum
    intro j hj
    have eq : j.1 + j.2 = h := by simpa using hj
    exact eq ▸ (ih j.1).mul (hz j.2)

theorem psiInverse_homogeneous (i : V) (Z : PowerSeries (MvPolynomial V R))
    (hz : ∀ h, (PowerSeries.coeff h Z).IsHomogeneous h) (h : ℕ) :
    (PowerSeries.coeff h (psiInverse i Z)).IsHomogeneous h := by
  rw [psiInverse,PowerSeries.coeff_mk]
  apply IsHomogeneous.sum
  intro n hn
  have ht : n < h := Finset.mem_range.mp hn
  have hp : ((X i : MvPolynomial V R)^(n+1)).IsHomogeneous (n+1) := by
    simpa using (isHomogeneous_X R i).pow (n+1)
  have hg := (hp.mul (psiInverse_pow_homogeneous Z hz n (h-(n+1)))).neg
  rwa [Nat.add_sub_of_le ht] at hg

theorem psiInverse_cut (i : V) (Z : PowerSeries (MvPolynomial V R))
    (h A : ℕ) (hh : h ≤ A) :
    PowerSeries.coeff h (psiInverse i Z) =
      PowerSeries.coeff h (∑ n ∈ Finset.range A,
        -(PowerSeries.C ((X i)^(n+1)) * (PowerSeries.X^(n+1) * Z^n))) := by
  rw [psiInverse,PowerSeries.coeff_mk,map_sum]
  trans ∑ n ∈ Finset.range h, PowerSeries.coeff h
      (-(PowerSeries.C ((X i)^(n+1)) * (PowerSeries.X^(n+1) * Z^n)))
  · apply Finset.sum_congr rfl
    intro n hn
    exact (show PowerSeries.coeff h
      (-(PowerSeries.C ((X i)^(n+1)) * (PowerSeries.X^(n+1) * Z^n))) =
        -((X i)^(n+1) * PowerSeries.coeff (h-(n+1)) (Z^n)) by
      rw [map_neg,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',
        if_pos (show n+1 ≤ h from Finset.mem_range.mp hn)]).symm
  · apply Finset.sum_subset (Finset.range_mono hh)
    intro n _ hn
    have ht : ¬ n+1 ≤ h := fun hl => hn (Finset.mem_range.mpr hl)
    rw [map_neg,PowerSeries.coeff_C_mul,PowerSeries.coeff_X_pow_mul',if_neg ht,mul_zero,neg_zero]

#print axioms psiInverse_homogeneous
#print axioms psiInverse_cut
end
end Q484.Signed.Direct

