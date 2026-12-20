import Q484.SignedFull.DirectPsiExpMass
import Q484.SignedFull.DirectPsiChartSeries

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Smooth Q484.Crystal MvPolynomial
open scoped Classical
variable {I J F V A : Type} [Field F] (φ : F →+* ℂ)
set_option maxHeartbeats 1500000

private theorem layerNegLe (P : PowerSeries (MvPolynomial V (MvPolynomial A F))) (h : ℕ) :
    psiLayerMass φ (-P) h ≤ psiLayerMass φ P h := by
  unfold psiLayerMass
  rw [map_neg]
  refine le_trans ?_ (psiPolyMass_partial φ _ (-PowerSeries.coeff h P).support)
  unfold psiPolyMass
  refine Finset.sum_le_sum fun t _ => ?_
  rw [MvPolynomial.coeff_neg,map_neg,← zero_sub]
  exact (simplexMass_sub _ _).trans (by simp [simplexMass])

private theorem layerTimesLe (P Q : PowerSeries (MvPolynomial V (MvPolynomial A F)))
    {D : ℝ} (hd : 0 ≤ D) (hp : ∀ h, psiLayerMass φ P h ≤ D^h)
    (hq : ∀ h, psiLayerMass φ Q h ≤ D^h) (h : ℕ) :
    psiLayerMass φ (P*Q) h ≤ (2*D)^h := by
  refine (psiLayerMass_mul φ P Q h).trans ?_
  rw [Finset.Nat.sum_antidiagonal_eq_sum_range_succ
    (fun i j => psiLayerMass φ P i * psiLayerMass φ Q j)]
  calc
    _ ≤ ∑ _i ∈ Finset.range (h+1), D^h := by
      refine Finset.sum_le_sum fun i hi => ?_
      refine (mul_le_mul (hp i) (hq (h-i)) (psiLayerMass_nonneg φ _ _) (by positivity)).trans ?_
      rw [← pow_add,Nat.add_sub_of_le (Nat.le_of_lt_succ (Finset.mem_range.mp hi))]
    _ ≤ _ := by
      rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,mul_pow]
      apply mul_le_mul_of_nonneg_right _ (by positivity)
      exact_mod_cast (Nat.lt_two_pow_self (n:=h))

variable [CharZero F] (g₂ : F) (n₀ : ℕ) (row col : J → I) (u : PowerSeries F)
  (j : J) {B : ℝ}

theorem psiCorrection_mass (sign : Bool) (hB : 1 ≤ B) (hn : (n₀:ℝ) ≤ B)
    (hh : ∀ h, psiLayerMass φ (psiHExponent g₂ (directPsiShift n₀ g₂ (row j))
      (J:=J) (col j)) h ≤ B^h)
    (hu : ∀ h, ‖φ (PowerSeries.coeff h u)‖ ≤ B^h)
    (hv : ∀ h, ‖φ (PowerSeries.coeff h u⁻¹)‖ ≤ B^h) (h : ℕ) :
    psiLayerMass φ (psiCorrection g₂ n₀ row col u j sign) h ≤ (8*B)^h := by
  have hb : 0 ≤ B := by linarith
  let P := psiTorusExponent g₂ n₀ (directPsiShift n₀ g₂ (row j)) col j
  have hp (k : ℕ) : psiLayerMass φ P k ≤ (2*B)^k := by
    unfold P psiTorusExponent
    refine (psiLayerMass_add φ _ _ k).trans ((add_le_add le_rfl (hh k)).trans ?_)
    rw [psiLayerMass,PowerSeries.coeff_C_mul,PowerSeries.coeff_X]
    split
    · next he =>
      subst k
      rw [mul_one,pow_one,pow_one]
      have hsingle {v : MarkParam I J} (p : MvPolynomial (ChosenGenerator I J) F) :
          psiPolyMass φ (C p * X v) ≤ simplexMass (MvPolynomial.map φ p) := by
        rw [← pow_one (X v : MvPolynomial _ _),X_pow_eq_monomial,C_mul_monomial,mul_one]
        exact psiPolyMass_monomial φ _ _
      refine (add_le_add (hsingle _) le_rfl).trans ?_
      rw [map_mul,map_C,map_X,map_natCast]
      refine (add_le_add ((simplexMass_mul _ _).trans
        (mul_le_mul (simplexMass_C _) (simplexMass_X _) (simplexMass_nonneg _) (norm_nonneg _))) le_rfl).trans ?_
      rw [Complex.norm_natCast,mul_one]
      linarith
    · rw [mul_zero,show psiPolyMass φ (0 : MvPolynomial (MarkParam I J)
        (MvPolynomial (ChosenGenerator I J) F)) = 0 by simp [psiPolyMass],zero_add]
      exact pow_le_pow_left₀ hb (by linarith) _
  have h0 : PowerSeries.constantCoeff P = 0 := psiTorusExponent_zero _ _ _ _ _
  rw [show 8*B = 2*(2*(2*B)) by ring,psiCorrection]
  apply layerTimesLe φ _ _ (by positivity)
  · intro k
    exact (psiScalarUnit_mass φ J (col j) _ (by split; exact hu; exact hv) k).trans
      (pow_le_pow_left₀ hb (by linarith) _)
  · cases sign
    · exact psiExp_mass φ (-P) (by simp [h0]) (fun k => (layerNegLe φ P k).trans (hp k))
    · exact psiExp_mass φ P h0 hp

#print axioms psiCorrection_mass
end Q484.Signed.Direct
