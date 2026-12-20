import Q484.SignedFull.DirectFinalJetExpSeries
namespace Q484.HeightGrid
open MvPowerSeries Q484.Signed.Direct
variable {K : Type} [Field K] [CharZero K] {d : ℕ}
theorem chosenPowerExp (v : Fin d → K) (i : Fin d) :
    pderiv i (finalJetExp v) = C (v i) * finalJetExp v := by
  apply MvPowerSeries.ext
  intro m
  rw [coeff_pderiv,coeff_C_mul,finalJetExp_coeff,finalJetExp_coeff]
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i),
    ← Finset.mul_prod_erase _ (fun j => v j ^ m j / ((m j).factorial : K)) (Finset.mem_univ i)]
  have h : (∏ j ∈ Finset.univ.erase i, v j ^ (m + Finsupp.single i 1 : Fin d →₀ ℕ) j /
      (((m + Finsupp.single i 1 : Fin d →₀ ℕ) j).factorial : K)) =
      ∏ j ∈ Finset.univ.erase i, v j ^ m j / ((m j).factorial : K) := by
    apply Finset.prod_congr rfl
    intro j hj
    simp [Finsupp.single_apply,Ne.symm (Finset.mem_erase.mp hj).1]
  rw [h]
  simp only [Finsupp.add_apply,Finsupp.single_eq_same,Nat.factorial_succ,
    Nat.cast_mul,Nat.cast_succ,pow_succ]
  have h₀ : (m i : K) + 1 ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (m i)
  field_simp
  <;> ring
#print axioms chosenPowerExp
end Q484.HeightGrid

