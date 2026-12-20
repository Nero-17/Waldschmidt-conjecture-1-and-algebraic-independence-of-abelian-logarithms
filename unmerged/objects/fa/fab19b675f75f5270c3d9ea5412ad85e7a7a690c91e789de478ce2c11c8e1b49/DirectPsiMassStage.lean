import Q484.SignedFull.DirectPsiNodeMassSum
import Q484.SignedFull.DirectPsiChartNode
import Q484.HeightFull.ChosenStageMass
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Readout Q484.Scales Filter
theorem psiTotal_mass_input {F I J A : Type} [Field F] [CharZero F]
    [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
    (σ : F →ₐ[ℚ] ℂ) (T : ChosenTotalSeries I J A F)
    (small : I → F) (cut L : ℕ)
    {B M : ℝ} (hb : 1 ≤ B) (hn : (L:ℝ) ≤ B)
    (hs : ∀ i, ‖σ (small i)‖ ≤ B) (hm : 0 ≤ M)
    (hh : ∀ h, (PowerSeries.coeff h T).IsHomogeneous h)
    (hq : ∀ h ≤ cut, ∀ t, simplexMass (MvPolynomial.map σ.toRingHom (chosenTotalCoeff T h t)) ≤ M)
    (j : A →₀ ℕ) :
    nodeMass σ L ((chosenPsiCut (chosenTotalTerms T) (chosenTotalCoeff T)
      chosenTotalIndex small cut).coeff j) ≤
      ((cut:ℝ)+1)^(Fintype.card (MarkParam I J)+1)*M*B^cut := by
  refine (chosenPsiCut_nodeMass σ L _ _ _ _ _ hb hn hs ?_ hm j).trans ?_
  · intro h h' t _ m
    have hu := simplexMass_partial (MvPolynomial.map σ.toRingHom (chosenTotalCoeff T h t)) {m}
    rw [Finset.sum_singleton,coeff_map] at hu
    exact hu.trans (hq h h' t)
  calc
    _ ≤ ∑ _ ∈ Finset.range (cut+1),
        ((cut:ℝ)+1)^Fintype.card (MarkParam I J)*(M*B^cut) := by
      refine Finset.sum_le_sum fun h h' => ?_
      have hc := Nat.le_of_lt_succ (Finset.mem_range.mp h')
      have hc' := (chosenTotalTerms_card T h (hh h)).trans
        (Nat.pow_le_pow_left (Nat.succ_le_succ hc) _)
      rw [Finset.sum_const,nsmul_eq_mul]
      exact mul_le_mul (by exact_mod_cast hc') (mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ hb hc) hm) (by positivity) (by positivity)
    _ = _ := by rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,pow_succ]; push_cast; ring

set_option maxHeartbeats 1400000 in
theorem psiChart_mass_stage (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W)
    (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n₀ : ℕ)
    {I J : Type} [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)] (depth a : ℕ) :
    let u := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ m : ℕ in atTop, ∀ {F : Type} [Field F] [CharZero F] {K : PsiAxis I → Type}
      (σ : F →ₐ[ℚ] ℂ) (row col : J → I) (e : Sigma K ≃ J) (p : MvPolynomial (Unit × P K) F)
      (small : I → F) (cut : ℕ) (L : ℕ) {P₀ : ℝ},
      (m:ℝ) ≤ P₀ → P₀ * (smoothR m)^a ≤ (m:ℝ)^2 →
      (cut:ℝ) ≤ P₀*(smoothR m)^a → (p.totalDegree:ℝ) ≤ P₀*(smoothR m)^a →
      simplexMass (MvPolynomial.map σ.toRingHom p) ≤ Real.exp (P₀*(smoothR m)^a) →
      L ≤ m^depth → (∀ i, ‖σ (small i)‖ ≤ (m:ℝ)^depth) →
      let S := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n₀ row col
        (PowerSeries.map (algebraMap ℚ F) u) e p
      ∀ j, nodeMass σ L ((chosenPsiCut (chosenTotalTerms S) (chosenTotalCoeff S)
        chosenTotalIndex small cut).coeff j) ≤ Real.exp (P₀*(smoothR m)^(a+4)) := by
  intro u
  obtain ⟨C₀,hC,hq⟩ := psiChartSeries_uniform E W T hw hflow n₀
  filter_upwards [Q484.Height.chosenStageMass (depth+1)
    (Fintype.card (MarkParam I J)+1) a, tendsto_natCast_atTop_atTop.eventually
      (eventually_ge_atTop C₀)] with m budget hm
  intro F _ _ K σ row col e p small cut L P₀ hp hsize hc hd hmass hL hs S j
  have hm1 : 1 ≤ (m:ℝ) := hC.trans hm
  have hm0 := simplexMass_nonneg (MvPolynomial.map σ.toRingHom p)
  have hq' (h : ℕ) (hh : h ≤ cut) (t : MarkParam I J →₀ ℕ) :
      simplexMass (MvPolynomial.map σ.toRingHom (chosenTotalCoeff S h t)) ≤
        simplexMass (MvPolynomial.map σ.toRingHom p) * 2^p.totalDegree * C₀^cut :=
    (hq σ.toRingHom row col e p h t).trans (mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ hC hh) (by positivity))
  refine (psiTotal_mass_input σ S small cut L (one_le_pow₀ hm1) (by exact_mod_cast hL)
    hs (by positivity) (psiChartSeries_hom _ _ _ _ _ _ _) hq' j).trans ?_
  exact budget hp hsize hc hd (simplexMass_nonneg _) hmass (by positivity)
    (pow_le_pow_right₀ hm1 (Nat.le_succ depth)) (zero_le_one.trans hC)
    (hm.trans (le_self_pow₀ hm1 (Nat.succ_ne_zero _)))
#print axioms psiChart_mass_stage
end Q484.Signed.Direct
