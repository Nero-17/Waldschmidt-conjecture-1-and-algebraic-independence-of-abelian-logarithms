import Q484.SignedFull.DirectPsiChartNode
import Q484.Criterion.JetCoefficients
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion
set_option maxHeartbeats 1100000 in
theorem psiChart_node_uniform (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n₀ : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∀ {F I J : Type} [Field F] [CharZero F]
      [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)] {K : PsiAxis I → Type}
      (σ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (small : I → F) (cut : ℕ) {L : ℕ} (x : MarkParam I J → Fin L) {B : ℝ},
      1 ≤ B → (L:ℝ) ≤ B → (∀ i, ‖σ (small i)‖ ≤ B) →
      let S := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      let q := MvPolynomial.map (eval (fun i => gridNode F (x i)))
        (chosenPsiCut (chosenTotalTerms S) (chosenTotalCoeff S) chosenTotalIndex small cut)
      q.totalDegree ≤ 2*cut+p.totalDegree ∧ ∀ j, ‖σ (q.coeff j)‖ ≤
        ((cut:ℝ)+1)^(Fintype.card (MarkParam I J)+1)*
          (simplexMass (MvPolynomial.map σ p) * 2^p.totalDegree * C₀^cut)*B^cut := by
  intro u
  obtain ⟨C₀,hC,hq⟩ := psiChartSeries_uniform E W T hw hflow n₀
  refine ⟨C₀,hC,?_⟩
  intro F I J _ _ _ _ K σ row col e p small cut L x B hB hL hs S q
  have hm := simplexMass_nonneg (MvPolynomial.map σ p)
  refine psiTotal_node σ S small cut _ hB ?_ hs (by positivity)
    (psiChartSeries_hom _ _ _ _ _ _ _) ?_ ?_
  · intro i
    rw [gridNode,map_natCast,Complex.norm_natCast]
    exact le_trans (by exact_mod_cast (x i).isLt.le) hL
  · intro h hh t
    exact (psiChartSeries_degree _ _ _ _ _ _ _ h t).trans (by omega)
  · intro h hh t
    exact (hq σ row col e p h t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hC hh) (by positivity))
#print axioms psiChart_node_uniform
end Q484.Signed.Direct
