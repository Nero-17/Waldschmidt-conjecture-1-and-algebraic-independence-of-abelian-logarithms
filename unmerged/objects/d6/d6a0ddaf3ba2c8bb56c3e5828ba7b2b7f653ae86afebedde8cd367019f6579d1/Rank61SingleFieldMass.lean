import Q484.HeightFull.Rank61SingleRow
import Q484.SignedFull.DirectPsiRawFieldRecv

namespace Q484.HeightGrid
open Q484.Crystal Q484.CrystalFull Q484.Smooth Q484.Readout Q484.Signed.Direct MvPolynomial
open scoped Classical
variable {I J F : Type} [Field F] [CharZero F] {d D : ℕ}
    [Fintype J] [DecidableEq J] [Fintype (Col I J)] [DecidableEq (Col I J)]
    (π : Fin D → Fin d) (n : ℕ) (g₂ : F) (t : I → F) (row col : J → I)
    (e : Fin D ≃ Col I J)
set_option maxHeartbeats 2400000

theorem rank61SingleFieldMass (φ : F →+* ℂ) {H : ℝ} (hH : 1 ≤ H)
    (hg : ‖φ (g₂/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) :
    simplexMass (MvPolynomial.map φ (rank61SingleFields π (rawPsiField n g₂ t row col e) i j)) ≤
      (D:ℝ) * ((8+H+H^2)*((n:ℝ)+1)) := by
  rw [rank61SingleFields,map_sum]
  refine (simplexMass_sum _ _).trans ?_
  have h0 : 0 ≤ H := zero_le_one.trans hH
  calc
    _ ≤ ∑ _l : Fin D, (8+H+H^2)*((n:ℝ)+1) := by
      refine Finset.sum_le_sum fun l _ => ?_
      by_cases hl : π l = i
      · rw [if_pos hl]
        exact rawPsiField_mass n g₂ t row col e φ hH hg ht l j
      · rw [if_neg hl,map_zero]
        simp only [simplexMass,support_zero,Finset.sum_empty]
        positivity
    _ = _ := by simp

theorem rank61SingleFieldRecv {K : Type} [NormedField K] [IsUltrametricDist K]
    (φ : F →+* K) {H : ℝ} (hH : 1 ≤ H) (h2 : ‖φ (2:F)⁻¹‖ ≤ H)
    (hg : ‖φ (g₂/2)‖ ≤ H) (ht : ∀ i, ‖φ (t i)‖ ≤ H)
    (i : Fin d) (j : PsiGenerator I J) (m : PsiGenerator I J →₀ ℕ) :
    ‖φ ((rank61SingleFields π (rawPsiField n g₂ t row col e) i j).coeff m)‖ ≤
      8+H+H^2 := by
  rw [rank61SingleFields,coeff_sum,map_sum]
  have h0 : 0 ≤ H := zero_le_one.trans hH
  have hb : 0 ≤ 8+H+H^2 := by positivity
  refine IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg hb ?_
  intro l _
  by_cases hl : π l = i
  · rw [if_pos hl]
    exact rawPsiField_recv n g₂ t row col e φ hH h2 hg ht l j m
  · simpa [hl] using hb

#print axioms rank61SingleFieldMass
#print axioms rank61SingleFieldRecv
end Q484.HeightGrid
