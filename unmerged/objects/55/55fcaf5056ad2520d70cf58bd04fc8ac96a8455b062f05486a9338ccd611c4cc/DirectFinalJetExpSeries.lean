import Q484.SignedFull.DirectFinalJetConvSeries
import Q484.SignedFull.DirectFinalJetExpBinom

namespace Q484.Signed.Direct
open MvPowerSeries Q484.Mixed
noncomputable section
variable {K : Type} [Field K] {n : ℕ}

def finalJetExp (w : Fin n → K) : MvPowerSeries (Fin n) K :=
  MvPowerSeries.mk fun m => ∏ i, w i ^ m i / ((m i).factorial : K)

theorem finalJetExp_coeff (w : Fin n → K) (m : Fin n →₀ ℕ) :
    coeff m (finalJetExp w) = ∏ i, w i ^ m i / ((m i).factorial : K) := by
  simp [finalJetExp]

theorem finalJetExp_coeff_fun (w : Fin n → K) (k : Fin n → ℕ) :
    coeff (Finsupp.equivFunOnFinite.symm k) (finalJetExp w) =
      ∏ i, w i ^ k i / ((k i).factorial : K) := by
  have h (i : Fin n) : Finsupp.equivFunOnFinite.symm k i = k i :=
    congrFun (Finsupp.equivFunOnFinite.apply_symm_apply k) i
  simp only [finalJetExp_coeff, h]

theorem finalJetExp_add [CharZero K] (v w : Fin n → K) :
    finalJetExp (v+w) = finalJetExp v * finalJetExp w := by
  apply MvPowerSeries.ext
  intro m
  obtain ⟨k, rfl⟩ := Finsupp.equivFunOnFinite.symm.surjective m
  rw [← jetConvolution_coeff_mul]
  have box : Finset.Iic k = Fintype.piFinset (fun i => Finset.Iic (k i)) := by
    ext b
    simp only [Finset.mem_Iic, Fintype.mem_piFinset]
    rfl
  simp only [jetConvolution, box, finalJetExp_coeff_fun, Pi.add_apply, Pi.sub_apply,
    finalJetExp_binom]
  rw [Finset.prod_univ_sum]
  exact Finset.sum_congr rfl fun _ _ => Finset.prod_mul_distrib

theorem finalJetExp_zero : finalJetExp (0 : Fin n → K) = 1 := by
  classical
  apply MvPowerSeries.ext
  intro m
  rw [finalJetExp_coeff, MvPowerSeries.coeff_one]
  by_cases hm : m = 0
  · subst m
    simp
  · have h : ∃ i, m i ≠ 0 := by
      by_contra! hn
      exact hm (Finsupp.ext hn)
    obtain ⟨i,hi⟩ := h
    rw [Finset.prod_eq_zero (Finset.mem_univ i) (by simp [zero_pow hi])]
    simp [hm, Ne.symm hm]

#print axioms finalJetExp_zero
#print axioms finalJetExp_add
end
end Q484.Signed.Direct

