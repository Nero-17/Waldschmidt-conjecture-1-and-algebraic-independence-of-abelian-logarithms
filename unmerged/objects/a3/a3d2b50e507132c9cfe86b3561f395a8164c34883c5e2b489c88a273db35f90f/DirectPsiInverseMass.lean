import Q484.SignedFull.DirectPsiInverse
import Q484.SignedFull.DirectPsiMassRadius

namespace Q484.Signed.Direct
open Q484.Smooth MvPolynomial
variable {V A F : Type} [Field F] (φ : F →+* ℂ)

private theorem psiNegXPow (i : V) (n : ℕ) :
    psiPolyMass φ (-(X i ^ n) : MvPolynomial V (MvPolynomial A F)) ≤ 1 := by
  have e : (-(X i ^ n) : MvPolynomial V (MvPolynomial A F)) =
      monomial (Finsupp.single i n) (-1) := by
    rw [map_neg,X_pow_eq_monomial]
  rw [e]
  refine (psiPolyMass_monomial φ _ _).trans ?_
  rw [map_neg,map_one,← map_one (C : ℂ →+* MvPolynomial A ℂ),← map_neg]
  simpa using (simplexMass_C (ι := A) (-1))

theorem psiInverse_mass_of_pow (i : V) (Z : PowerSeries (MvPolynomial V (MvPolynomial A F)))
    {B : ℝ} (hb : 1 ≤ B)
    (hp : ∀ n h : ℕ, psiLayerMass φ (Z^n) h ≤ 2^n * (2*B)^h) (h : ℕ) :
    psiLayerMass φ (psiInverse i Z) h ≤ (4*B)^h := by
  have hb' : 1 ≤ 2*B := by linarith
  unfold psiLayerMass
  rw [psiInverse,PowerSeries.coeff_mk]
  refine (psiPolyMass_sum φ _ _).trans ?_
  calc
    _ ≤ ∑ _n ∈ Finset.range h, (2*B)^h := by
      refine Finset.sum_le_sum fun n hn => ?_
      have hn' : n < h := Finset.mem_range.mp hn
      rw [← neg_mul]
      refine (psiPolyMass_mul φ _ _).trans ?_
      refine (mul_le_mul_of_nonneg_right (psiNegXPow φ i (A:=A) (n+1))
        (psiPolyMass_nonneg φ _)).trans ?_
      rw [one_mul]
      refine (hp n (h-(n+1))).trans ?_
      refine (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by norm_num : (0:ℝ) ≤ 2)
        (show 2 ≤ 2*B by linarith) n) (by positivity)).trans ?_
      rw [← pow_add]
      exact pow_le_pow_right₀ hb' (by omega)
    _ ≤ (4*B)^h := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,show 4*B = 2*(2*B) by ring,mul_pow (2:ℝ) (2*B)]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n:=h)).le

#print axioms psiInverse_mass_of_pow
theorem psiInverse_mass (i : V) (Z : PowerSeries (MvPolynomial V (MvPolynomial A F)))
    {B : ℝ} (hb : 1 ≤ B) (hp : ∀ h, psiLayerMass φ Z h ≤ B^h) (h : ℕ) :
    psiLayerMass φ (psiInverse i Z) h ≤ (4*B)^h :=
  psiInverse_mass_of_pow φ i Z hb (psiLayerMass_pow φ Z hb hp) h

#print axioms psiInverse_mass
end Q484.Signed.Direct


