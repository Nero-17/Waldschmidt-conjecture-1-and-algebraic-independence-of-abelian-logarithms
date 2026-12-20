import Q484.SignedFull.DirectPsiGridStage
import Q484.HeightFull.ChosenStageMass

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion Q484.Scales Filter
set_option maxHeartbeats 1400000 in
theorem singlePsiNode83 (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n₀ : ℕ)
    {I J : Type} [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)] (depth a u₀ v₀ : ℕ) (ha : a+4 ≤ u₀) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (σ : F →+* ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (small : I → F) (cut : ℕ) {L : ℕ} (x : MarkParam I J → Fin L) {P₀ : ℝ},
      (m:ℝ) ≤ P₀ → P₀ * (smoothR m)^(u₀+v₀+50) ≤ (m:ℝ)^2 →
      (cut:ℝ) ≤ P₀*(smoothR m)^a → (p.totalDegree:ℝ) ≤ P₀*(smoothR m)^a →
      simplexMass (MvPolynomial.map σ p) ≤ Real.exp (P₀*(smoothR m)^a) →
      L ≤ m^depth → (∀ i, ‖σ (small i)‖ ≤ (m:ℝ)^depth) →
      let S := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      let q := chosenPsiCut (chosenTotalTerms S) (chosenTotalCoeff S) chosenTotalIndex small cut
      let t := MvPolynomial.map σ (MvPolynomial.map (eval (fun i => gridNode F (x i))) q)
      (t.totalDegree : ℝ) ≤ P₀*(smoothR m)^u₀ ∧
        ∀ j, ‖t.coeff j‖ ≤ Real.exp (P₀*(smoothR m)^u₀) := by
  intro u
  filter_upwards [@psiChart_node_stage E W T hw hflow n₀ I J _ _ depth a,
    smooth_top.eventually (eventually_ge_atTop 2)] with m family hr₂
  intro F _ _ K σ row col e p small cut L x P₀ hp hsize hc hd hmass hL hs S q t
  have hpp : 0 ≤ P₀ := (Nat.cast_nonneg _).trans hp
  have hr : 1 ≤ smoothR m := le_trans (by norm_num) hr₂
  have h₁ : P₀*(smoothR m)^a ≤ (m:ℝ)^2 :=
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr (by omega : a ≤ u₀+v₀+50)) hpp).trans hsize
  have he : P₀*(smoothR m)^(a+4) ≤ P₀*(smoothR m)^u₀ :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hr ha) hpp
  have h₂ : 3*(P₀*(smoothR m)^a) ≤ P₀*(smoothR m)^u₀ := by
    calc
      _ ≤ (P₀*(smoothR m)^a)*(smoothR m)^4 := by
        rw [mul_comm 3]
        exact mul_le_mul_of_nonneg_left (le_trans (by norm_num : (3:ℝ) ≤ 2^4)
          (pow_le_pow_left₀ (by norm_num) hr₂ _)) (by positivity)
      _ = P₀*(smoothR m)^(a+4) := by rw [pow_add,mul_assoc]
      _ ≤ _ := he
  obtain ⟨hdeg,hm⟩ := family σ row col e p small cut x hp h₁ hc hd hmass hL hs
  let g := MvPolynomial.map (eval (fun i => gridNode F (x i))) q
  have ht : t.totalDegree = g.totalDegree := by
    change (MvPolynomial.map σ g).totalDegree = g.totalDegree
    simp only [totalDegree, support_map_of_injective g σ.injective]
  constructor
  · rw [ht]
    refine (Nat.cast_le.mpr (show g.totalDegree ≤ 2*cut + p.totalDegree from hdeg)).trans ?_
    push_cast
    linarith only [h₂,hc,hd]
  · intro j
    change ‖(MvPolynomial.map σ g).coeff j‖ ≤ _
    rw [coeff_map]
    exact (hm j).trans (Real.exp_le_exp.mpr he)
#print axioms singlePsiNode83
end Q484.Signed.Direct
