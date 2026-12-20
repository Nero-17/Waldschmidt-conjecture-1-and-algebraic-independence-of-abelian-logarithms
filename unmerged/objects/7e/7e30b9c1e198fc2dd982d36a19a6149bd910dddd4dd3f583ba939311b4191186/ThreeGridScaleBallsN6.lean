import Q484.MixedSlots.ThreeGridCommonBallsN6
import Q484.FourierCut.GridMargin
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal Q484.Tubes Q484.FourierCut
open Q484.Arch Q484.Scales Metric Filter WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true
theorem threeGridScaleBallsN6 {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
    {D : ℕ} {ι : Type} [Fintype ι] {E : ι → WeierstrassCurve.Affine K}
    (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
    (slot : ι → Fin 2 ↪ Fin D)
    (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)]) (hd : 0 < D)
    {m deg : ℕ → ℕ} (scale : PaperScale m deg) {k : ℕ} (hk : 0 < k) :
    let pp := fun i => threeShiftPair (E := fun _ => E i) (fun _ => d i) (fun _ => hi i) 0
    let gen := threeGridManyVectorN6 pp (threeGridManyZN6 d e slot) (threeGridManyWN6 d e slot hi)
    ∀ᶠ b : ℕ in atTop, ∀ᶠ n in atTop,
      let x := smoothR (m n)
      let N := m n ^ k
      let η := (x ^ b)⁻¹
      let ρ := (x ^ ((b : ℝ)+1))⁻¹
      let W := (2:ℝ)^⌈x^2⌉₊
      0 < N ∧ 0 < η ∧ η ≤ 1 ∧ 0 < ρ ∧
      ∃ (bad : Finset (Fin D → Fin N)) (S : Set (Fin D → ℝ)),
        bad.card * ⌊x⌋₊ ^ 40 ≤ Fintype.card (Fin D → Fin N) ∧
        (∀ a ∉ bad, 3 * η ≤ Metric.infDist (gridPoint a) Sᶜ) ∧
        (∀ y ∈ S, ∀ i, η ≤ y i ∧ y i ≤ 1 - η) ∧
        generatorBalls gen S η ρ W ∧
        ∀ {F : Type} [Field F] (τ : F →+* ℂ) (q : MvPolynomial (ι × Fin 3) F) (H : ℕ),
          (∑ j ∈ q.support, ‖τ (q.coeff j)‖) * W ^ q.totalDegree ≤ (2:ℝ)^H →
          ∀ a, η < Metric.infDist a Sᶜ →
            AnalyticOnNhd ℂ (conjugatePolynomial τ q gen) (closedBall (fun j => (a j : ℂ)) ρ) ∧
            ∀ y ∈ closedBall (fun j => (a j : ℂ)) ρ, ‖conjugatePolynomial τ q gen y‖ ≤ (2:ℝ)^H := by
  intro pp gen
  obtain ⟨p,c,C,hc,_,run⟩ := threeGridCommonBallsN6 d e slot hi hd
  filter_upwards [Q484.FourierCut.grid_margin scale D p k hk c C hc] with b hb
  have hsmall := ((scale.R_D (b : ℝ) zero_lt_one).trans (scale.D_m 1 zero_lt_one)).def
    (show (0:ℝ) < 1 by norm_num)
  filter_upwards [hb,run scale (Nat.cast_nonneg (α := ℝ) b),hsmall] with n hn hr hi'
  intro x N η ρ W
  obtain ⟨T,B,hN,hT,hC,he,_,hpos,hle,_,hw,hcap,hcard⟩ := hn
  have hx : 0 < x := smoothR_pos _
  have hη : 0 < η := by unfold η; positivity
  have hle' : η ≤ 8 * η := by linarith
  have hs : x ^ b ≤ (m n : ℝ) := by
    change ‖x ^ (b : ℝ)‖ ≤ 1 * ‖(m n : ℝ) ^ (1 : ℝ)‖ at hi'
    simpa [Real.norm_eq_abs, abs_of_pos hx, abs_of_nonneg (pow_nonneg hx.le b),
      abs_of_nonneg (Nat.cast_nonneg (m n) : (0:ℝ) ≤ _)] using hi'
  have hm : 1 / (N : ℝ) ≤ η := by
    unfold η
    rw [← one_div]
    exact one_div_le_one_div_of_le (by positivity : 0 < x ^ b)
      (hs.trans (Nat.cast_le.mpr (Nat.le_self_pow hk.ne' _)))
  dsimp only at hr
  rw [Real.rpow_natCast] at hr
  have hwidth : (η + 3 * η) * N ≤ B :=
    le_trans (mul_le_mul_of_nonneg_right (add_le_add hle' (mul_le_mul_of_nonneg_left hle' (by norm_num)))
      (Nat.cast_nonneg N)) hw
  obtain ⟨bad,S,card,dist,edge,balls⟩ := hr N T hN hT hC
    ((mul_le_mul_of_nonneg_left hle' (by norm_num : (0:ℝ) ≤ 8)).trans he)
    (hm.trans hle') B _ η hη hwidth hcap hcard
  refine ⟨hN,hη,hle'.trans hle,by unfold ρ; positivity,bad,S,card,dist,edge,balls,?_⟩
  intro F _ τ q H hq a ha
  have hW : 1 ≤ W := one_le_pow₀ (by norm_num)
  have hh := polynomial_thickening τ q gen le_rfl hW balls hq a ha
  exact ⟨hh.1,hh.2.1⟩
#print axioms threeGridScaleBallsN6
end Q484.ChartPhysical
