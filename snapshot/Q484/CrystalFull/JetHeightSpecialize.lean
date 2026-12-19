import Q484.CrystalFull.JetSpecialize
import Q484.Smooth.SimplexMass

namespace Q484.CrystalFull
open MvPolynomial Q484.Smooth

theorem jetSpecialize_arch_bound {ι F : Type*} [Field F] (φ : F →+* ℂ) (w : F)
    (P : MvPolynomial ((ι × Fin 3) ⊕ Bool) F) (N : ℕ) (hd : P.totalDegree ≤ N) :
    simplexMass (MvPolynomial.map φ (jetSpecialize w P)) ≤
      simplexMass (MvPolynomial.map φ P) * max 1 ‖φ w‖ ^ N := by
  classical
  let L := max 1 ‖φ w‖
  have hl : 1 ≤ L := le_max_left _ _
  have hz (i : (ι × Fin 3) ⊕ Bool) :
      simplexMass (MvPolynomial.map φ (jetSpecializeVars w i)) ≤ L := by
    rcases i with i | j
    · rw [jetSpecializeVars,map_X]
      exact (simplexMass_X _).trans hl
    cases j
    · rw [jetSpecializeVars,map_zero]
      simpa [simplexMass] using (zero_le_one.trans hl)
    · rw [jetSpecializeVars,map_C]
      exact (simplexMass_C _).trans (le_max_right _ _)
  conv_lhs => rw [P.as_sum,map_sum,map_sum]
  conv_rhs =>
    unfold simplexMass
    rw [support_map_of_injective P φ.injective,Finset.sum_mul]
  refine (simplexMass_sum _ _).trans (Finset.sum_le_sum fun m hm => ?_)
  rw [jetSpecialize,aeval_monomial,coeff_map]
  change simplexMass (MvPolynomial.map φ
    (C (P.coeff m) * ∏ i ∈ m.support, jetSpecializeVars w i ^ m i)) ≤ _
  rw [map_mul,map_C,map_prod]
  apply (simplexMass_mul _ _).trans
  refine mul_le_mul (simplexMass_C _) ?_ (simplexMass_nonneg _) (norm_nonneg _)
  refine (simplexMass_prod _ _).trans ?_
  calc
    _ ≤ ∏ i ∈ m.support, L ^ m i := by
      refine Finset.prod_le_prod₀ (fun _ _ => simplexMass_nonneg _) fun i _ => ?_
      rw [map_pow]
      exact (simplexMass_pow _ _).trans (pow_le_pow_left₀ (simplexMass_nonneg _) (hz i) _)
    _ ≤ _ := by
      rw [Finset.prod_pow_eq_pow_sum]
      exact pow_le_pow_right₀ hl ((le_totalDegree hm).trans hd)

end Q484.CrystalFull
