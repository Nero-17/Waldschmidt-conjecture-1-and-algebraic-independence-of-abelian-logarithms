import Q484.SignedFull.DirectPsiGridUniform
import Q484.HeightFull.ChosenStageMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion Q484.Scales Filter
set_option maxHeartbeats 1400000 in
theorem psiChart_node_stage (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n₀ : ℕ)
    {I J : Type} [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)] (depth a : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (σ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (small : I → F) (cut : ℕ) {L : ℕ} (x : MarkParam I J → Fin L) {P₀ : ℝ},
      (m:ℝ) ≤ P₀ → P₀ * (smoothR m)^a ≤ (m:ℝ)^2 →
      (cut:ℝ) ≤ P₀*(smoothR m)^a → (p.totalDegree:ℝ) ≤ P₀*(smoothR m)^a →
      simplexMass (MvPolynomial.map σ p) ≤ Real.exp (P₀*(smoothR m)^a) →
      L ≤ m^depth → (∀ i, ‖σ (small i)‖ ≤ (m:ℝ)^depth) →
      let S := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      let q := MvPolynomial.map (eval (fun i => gridNode F (x i)))
        (chosenPsiCut (chosenTotalTerms S) (chosenTotalCoeff S) chosenTotalIndex small cut)
      q.totalDegree ≤ 2*cut+p.totalDegree ∧ ∀ j, ‖σ (q.coeff j)‖ ≤
        Real.exp (P₀*(smoothR m)^(a+4)) := by
  intro u
  obtain ⟨C₀,hC,hq⟩ := psiChart_node_uniform E W T hw hflow n₀
  filter_upwards [Q484.Height.chosenStageMass (depth+1)
    (Fintype.card (MarkParam I J)+1) a, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C₀)] with m budget hm
  intro F _ _ K σ row col e p small cut L x P₀ hp hsize hc hd hmass hL hs S q
  have hm1 : 1 ≤ (m:ℝ) := hC.trans hm
  obtain ⟨hdeg,ht⟩ := hq σ row col e p small cut x (one_le_pow₀ hm1)
    (by exact_mod_cast hL) hs
  refine ⟨hdeg,fun j => (ht j).trans ?_⟩
  exact budget hp hsize hc hd (simplexMass_nonneg _) hmass (by positivity)
    (pow_le_pow_right₀ hm1 (Nat.le_succ depth)) (zero_le_one.trans hC)
    (hm.trans (le_self_pow₀ hm1 (Nat.succ_ne_zero _)))
#print axioms psiChart_node_stage
end Q484.Signed.Direct
