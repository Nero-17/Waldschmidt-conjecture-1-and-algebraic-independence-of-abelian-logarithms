import Q484.SignedFull.DirectPsiMassEval
import Q484.SignedFull.DirectPsiHDegree

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Crystal Q484.Smooth MvPolynomial
variable {I J F : Type} [Field F] [CharZero F]
set_option maxHeartbeats 2000000

theorem psiHExponent_mass_eight (φ : F →+* ℂ) (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I)
    {B : ℝ} (hb : 1 ≤ B) (hw : ∀ i h, psiLayerMass φ (W i) h ≤ B^h)
    (hk : ∀ k, simplexMass (MvPolynomial.map φ (psiHKernel g₂ k)) ≤ B^(k+1)) (n : ℕ) :
    psiLayerMass φ (psiHExponent g₂ W j) n ≤ (8*B)^n := by
  have hp : 0 < B := by linarith
  rw [psiLayerMass,psiHExponent,PowerSeries.coeff_mk]
  refine (psiPolyMass_sum φ _ _).trans ?_
  refine le_trans (b := ∑ _k ∈ Finset.range n, (4*B)^n) ?_ ?_
  · refine Finset.sum_le_sum fun k hkn => ?_
    have hlt := Finset.mem_range.mp hkn
    have hx : psiPolyMass φ ((X (.inl (.inl (j,0))) : MvPolynomial (MarkParam I J)
        (MvPolynomial (ChosenGenerator I J) F))^(k+1)) ≤ 1 := by
      rw [X_pow_eq_monomial]
      exact (psiPolyMass_monomial φ _ _).trans (by rw [map_one]; exact simplexMass_one)
    refine (psiPolyMass_mul φ _ _).trans ((mul_le_of_le_one_left (psiPolyMass_nonneg φ _) hx).trans ?_)
    let m := n-(k+1)
    have he := psiRadiusMass_eval φ (2*B)⁻¹ m (by positivity) W
      (fun i => psiRadiusMass_half φ (W i) hb (hw i) m) (psiHKernel g₂ k)
    refine (psiLayerMass_of_radius φ _ (by positivity : 0 < 2*B) m).trans ?_
    refine (mul_le_mul_of_nonneg_right (he.trans (mul_le_mul (hk k)
      (pow_le_pow_right₀ (by norm_num : (1:ℝ) ≤ 2) (psiHKernel_degree g₂ k))
      (by positivity) (by positivity))) (by positivity)).trans ?_
    rw [pow_mul,show (2:ℝ)^2 = 4 by norm_num,← mul_pow,mul_comm B]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity)
      (show 2*B ≤ 4*B by linarith) m) (by positivity)).trans ?_
    rw [← pow_add,show k+1+m=n by unfold m; omega]
  · rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
    have hn : (n:ℝ) ≤ (2:ℝ)^n := by exact_mod_cast (Nat.lt_two_pow_self (n:=n)).le
    refine (mul_le_mul_of_nonneg_right hn (by positivity : 0 ≤ (4*B)^n)).trans ?_
    rw [← mul_pow,show 2*(4*B)=8*B by ring]

theorem psiHExponent_mass (φ : F →+* ℂ) (g₂ : F)
    (W : Fin 3 → ChosenTotalSeries I J (ChosenGenerator I J) F) (j : I)
    {B : ℝ} (hb : 1 ≤ B) (hw : ∀ i h, psiLayerMass φ (W i) h ≤ B^h)
    (hk : ∀ k, simplexMass (MvPolynomial.map φ (psiHKernel g₂ k)) ≤ B^(k+1)) (n : ℕ) :
    psiLayerMass φ (psiHExponent g₂ W j) n ≤ (16*B)^n :=
  (psiHExponent_mass_eight φ g₂ W j hb hw hk n).trans
    (pow_le_pow_left₀ (by linarith) (by linarith) _)

#print axioms psiHExponent_mass
end Q484.Signed.Direct
