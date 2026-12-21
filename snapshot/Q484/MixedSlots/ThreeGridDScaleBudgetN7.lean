import Q484.MixedSlots.ThreeGridDBudgetN7
import Q484.FourierCut.GridMargin
namespace Q484.Crystal.NeroFirstCopy
open Q484.ChartPhysical Q484.FourierCut Q484.Scales Q484.Arch Filter Metric
open scoped Matrix Classical PeriodPair
set_option maxHeartbeats 2600000
set_option backward.isDefEq.respectTransparency true

theorem threeGridDScaleBudgetN7 {I J : Type} [Fintype I] [Fintype J] [DecidableEq I]
    {D : ℕ} (e : Coord I J ≃ Fin D) (Ω₀ : Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : IsUnit Ω₀.det) (pp : Label I J → PeriodPair)
    {m deg : ℕ → ℕ} (scale : PaperScale m deg) {k : ℕ} (hk : 0 < k)
    (c₁ : ℝ) (ef : ℕ) (u T A C : ℝ) (bMin : ℕ) (a₁ : ℝ → ℕ)
    (costExp gridExp : ℝ → ℝ) :
    let τ := 2 * Real.pi * Complex.I
    let tangent := receiveMatrix e τ (fun _ => τ • Ω₀⁻¹)
    let z := fun i => threeGridDReadN7 e τ tangent i 0
    let w := fun i => threeGridDReadN7 e τ tangent i 1
    let gen := threeGridManyVectorN6 pp z w
    ∃ (ef₂ : ℕ) (ηWeight u₂ T₂ A₂ C₃ z₂ : ℝ),
      0 < ηWeight ∧ 45 ≤ u₂ ∧ 49 ≤ T₂ ∧ u₂ + 3 ≤ z₂ ∧ 10*c₁ ≤ z₂ ∧
      ef₂ = ef ∧ u ≤ u₂ ∧ T ≤ T₂ ∧ A₂ = A ∧ C₃ = C ∧
      ∃ b : ℕ, bMin ≤ b ∧
      ∀ accuracy : ℝ, 0 < accuracy →
      ∃ (E₀ K₂ C₀ b₀ cGrid : ℝ),
      2*(2*(z₂+1)+1) ≤ E₀ ∧ 0 ≤ C₀ ∧ 43 ≤ b₀ ∧ b₀+5 ≤ z₂ ∧ b₀+2 ≤ cGrid ∧
      b₀ = b ∧ costExp accuracy ≤ C₀ ∧ gridExp accuracy ≤ cGrid ∧
      K₂ = (2:ℝ)^30 * ((2*D+2 : ℕ):ℝ) + (2:ℝ)^30 * (a₁ accuracy : ℝ) ∧
      ∀ᶠ n in atTop,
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
        generatorBalls gen S η ρ W := by
  intro τ tangent z w gen
  obtain ⟨_,p,c,C',hc,_,run⟩ := threeGridDBudgetN7 e Ω₀ hΩ pp
  obtain ⟨b,hb,hmin,h43⟩ := ((grid_margin scale D p k hk c C' hc).and
    ((eventually_ge_atTop bMin).and (eventually_ge_atTop 43))).exists
  let z₂ : ℝ := max (max (max 45 u + 3) (10*c₁)) ((b:ℝ)+5)
  refine ⟨ef,1,max 45 u,max 49 T,A,C,z₂,zero_lt_one,le_max_left _ _,le_max_left _ _,
    (le_max_left _ _).trans (le_max_left _ _),(le_max_right _ _).trans (le_max_left _ _),
    rfl,le_max_right _ _,le_max_right _ _,rfl,rfl,b,hmin,?_⟩
  intro accuracy _
  refine ⟨2*(2*(z₂+1)+1),(2:ℝ)^30 * ((2*D+2 : ℕ):ℝ) + (2:ℝ)^30 * (a₁ accuracy : ℝ),max 0 (costExp accuracy),b,max ((b:ℝ)+2) (gridExp accuracy),
    le_rfl,le_max_left _ _,by exact_mod_cast h43,le_max_right _ _,le_max_left _ _,rfl,
    le_max_right _ _,le_max_right _ _,rfl,?_⟩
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
  exact ⟨hN,hη,hle'.trans hle,by unfold ρ; positivity,bad,S,card,dist,edge,balls⟩
#print axioms threeGridDScaleBudgetN7
end Q484.Crystal.NeroFirstCopy
