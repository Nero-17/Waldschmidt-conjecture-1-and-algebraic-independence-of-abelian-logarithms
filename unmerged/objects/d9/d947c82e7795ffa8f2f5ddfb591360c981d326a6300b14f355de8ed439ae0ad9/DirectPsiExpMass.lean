import Q484.SignedFull.DirectPsiLayerMass
import Q484.SignedFull.DirectPsiScalarUnit
import Q484.SignedFull.DirectPsiExp

namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
open scoped Classical
variable {I V A F : Type} [Field F] (φ : F →+* ℂ) {B : ℝ}
set_option maxHeartbeats 1400000

private theorem psiDoubleC_mass (x : F) :
    psiPolyMass φ (C (C x) : MvPolynomial V (MvPolynomial A F)) ≤ ‖φ x‖ := by
  refine (psiPolyMass_monomial φ 0 (C x : MvPolynomial A F)).trans ?_
  rw [MvPolynomial.map_C]
  exact simplexMass_C _

theorem psiScalarUnit_mass (J : Type) (j : I) (u : PowerSeries F)
    (hu : ∀ h, ‖φ (PowerSeries.coeff h u)‖ ≤ B^h) (h : ℕ) :
    psiLayerMass φ (psiScalarUnit J j u) h ≤ B^h := by
  rw [psiLayerMass,psiScalarUnit_coeff,X_pow_eq_monomial]
  change psiPolyMass φ (monomial _ _ * monomial 0 _) ≤ _
  rw [monomial_mul_monomial,one_mul]
  exact (psiPolyMass_monomial φ _ _).trans (by rw [MvPolynomial.map_C]; exact (simplexMass_C _).trans (hu h))

variable (P : PowerSeries (MvPolynomial V (MvPolynomial A F)))

theorem psiExp_mass_partial (h0 : PowerSeries.constantCoeff P = 0)
    (hp : ∀ h, psiLayerMass φ P h ≤ B^h) (N h : ℕ) :
    ∑ k ∈ Finset.range N, psiLayerMass φ (P^k) h ≤ (2*B)^h := by
  have hb : 0 ≤ B := by simpa using (psiLayerMass_nonneg φ P 1).trans (hp 1)
  have hz : psiLayerMass φ P 0 = 0 := by
    simp [psiLayerMass, PowerSeries.coeff_zero_eq_constantCoeff, h0, psiPolyMass]
  induction N generalizing h with
  | zero => simp only [Finset.range_zero,Finset.sum_empty]; positivity
  | succ N ih =>
    rw [Finset.sum_range_succ',pow_zero]
    have hone : psiLayerMass φ (1 : PowerSeries (MvPolynomial V (MvPolynomial A F))) h ≤ B^h := by
      rw [psiLayerMass,PowerSeries.coeff_one]
      split
      · subst h
        simpa using (psiDoubleC_mass (V:=V) (A:=A) φ 1)
      · simp only [psiPolyMass,support_zero,Finset.sum_empty]; positivity
    have hs (k : ℕ) : psiLayerMass φ (P^(k+1)) h ≤
        ∑ i ∈ Finset.range h, psiLayerMass φ (P^k) i * psiLayerMass φ P (h-i) := by
      rw [pow_succ]
      refine (psiLayerMass_mul φ _ _ _).trans ?_
      rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun i j => psiLayerMass φ (P^k) i * psiLayerMass φ P j),Finset.sum_range_succ]
      simp [hz]
    refine (add_le_add (Finset.sum_le_sum fun k _ => hs k) hone).trans ?_
    rw [Finset.sum_comm]
    have hg : (∑ i ∈ Finset.range h, (2:ℝ)^i) + 1 = 2^h := by
      induction h with
      | zero => simp
      | succ h ih => rw [Finset.sum_range_succ,pow_succ]; linarith
    calc
      _ ≤ (∑ i ∈ Finset.range h, (2:ℝ)^i*B^h) + B^h := by
        refine add_le_add (Finset.sum_le_sum fun i hi => ?_) le_rfl
        rw [← Finset.sum_mul]
        refine (mul_le_mul (ih i) (hp (h-i)) (psiLayerMass_nonneg φ _ _) (by positivity)).trans ?_
        rw [mul_pow,mul_assoc,← pow_add,Nat.add_sub_of_le (Finset.mem_range.mp hi).le]
      _ = _ := by rw [← Finset.sum_mul,← add_one_mul,hg,mul_pow]

variable [CharZero F]
theorem psiExp_mass (h0 : PowerSeries.constantCoeff P = 0)
    (hp : ∀ h, psiLayerMass φ P h ≤ B^h) (h : ℕ) :
    psiLayerMass φ (psiExp P) h ≤ (2*B)^h := by
  rw [psiLayerMass,psiExp_coeff P h0]
  refine (psiPolyMass_sum φ _ _).trans (le_trans (Finset.sum_le_sum ?_)
    (psiExp_mass_partial φ P h0 hp (h+1) h))
  intro k _
  refine (psiPolyMass_mul φ _ _).trans (mul_le_of_le_one_left (psiPolyMass_nonneg φ _) ?_)
  refine (psiDoubleC_mass φ _).trans ?_
  rw [map_inv₀,map_natCast,norm_inv,Complex.norm_natCast]
  exact inv_le_one_of_one_le₀ (Nat.one_le_cast.mpr k.factorial_pos)

#print axioms psiScalarUnit_mass
#print axioms psiExp_mass
end Q484.Signed.Direct

