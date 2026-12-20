import Q484.SignedFull.DirectPsiMassRadius
import Q484.SignedFull.DirectPsiMassEval
import Q484.SignedFull.DirectPsiHMass
import Q484.SignedFull.DirectPsiShiftMass
import Q484.SignedFull.DirectPsiKernelMass
import Q484.SignedFull.DirectPsiInverseMass
import Q484.SignedFull.DirectPsiCorrectionMass
import Q484.SignedFull.DirectPsiSubMass
import Q484.SignedFull.DirectPsiLayerCoeff
import Q484.SignedFull.DirectPsiChartMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
variable {F I J : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
set_option maxHeartbeats 1000000 in
theorem psiChartSeries_mass (φ : F →+* ℂ) (g₂ : F) (n₀ : ℕ) (row col : J → I)
    (u : PowerSeries F) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
    {B : ℝ} (hb : 1 ≤ B) (hn : (8 + ‖φ (g₂/2)‖) * n₀ + n₀ ≤ B)
    (hk : psiHKernelBound φ g₂ ≤ B)
    (hu : ∀ h, ‖φ (PowerSeries.coeff h u)‖ ≤ B^h)
    (hv : ∀ h, ‖φ (PowerSeries.coeff h u⁻¹)‖ ≤ B^h)
    (h : ℕ) (t : MarkParam I J →₀ ℕ) :
    simplexMass (MvPolynomial.map φ (chosenTotalCoeff (psiChartSeries g₂ n₀ row col u e p) h t)) ≤
      simplexMass (MvPolynomial.map φ p) * 2^p.totalDegree * (128*B)^h := by
  have hw (i : I) (r : Fin 3) (k : ℕ) :
      psiLayerMass φ (directPsiShift (J:=J) n₀ g₂ i r) k ≤ B^k :=
    (directPsiShift_mass φ n₀ g₂ i r k).trans (pow_le_pow_left₀ (by positivity) hn k)
  have hker (k : ℕ) : simplexMass (MvPolynomial.map φ (psiHKernel g₂ k)) ≤ B^(k+1) := by
    refine (psiHKernel_mass φ g₂ k).trans (pow_le_pow_left₀ ?_ hk _)
    unfold psiHKernelBound
    exact add_nonneg zero_le_one (mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => simplexMass_nonneg _))
  have hn' : (n₀:ℝ) ≤ B := le_trans (le_add_of_nonneg_left (by positivity)) hn
  have h8 : ∀ k : ℕ, B^k ≤ (8*B)^k := fun _ => pow_le_pow_left₀ (by linarith) (by linarith) _
  have ht (j : J) (s : Bool) (k : ℕ) :
      psiLayerMass φ (psiCorrection g₂ n₀ row col u j s) k ≤ (64*B)^k := by
    rw [show 64*B = 8*(8*B) by ring]
    exact psiCorrection_mass φ g₂ n₀ row col u j s (by linarith) (by linarith)
      (psiHExponent_mass_eight φ g₂ _ _ hb (hw (row j)) hker)
      (fun i => (hu i).trans (h8 i)) (fun i => (hv i).trans (h8 i)) k
  rw [show 128*B = 2*(64*B) by ring]
  refine psiRadiusMass_coeff φ _ (by linarith : 0 < 2*(64*B))
    (psiChartSeries_radius φ g₂ n₀ row col u e p h (by linarith : 0 < 64*B) ?_) le_rfl t
  intro i k _
  refine psiSubstitution_mass φ row col _ _ (by linarith : 0 ≤ 64*B) ?_ ht ?_ i k
  · exact fun a r l => (hw a r l).trans (pow_le_pow_left₀ (by linarith) (by linarith) _)
  · exact fun j l => (psiInverse_mass φ _ _ hb (hw (row j) 1) l).trans
      (pow_le_pow_left₀ (by linarith) (by linarith) _)
#print axioms psiChartSeries_mass
end Q484.Signed.Direct

