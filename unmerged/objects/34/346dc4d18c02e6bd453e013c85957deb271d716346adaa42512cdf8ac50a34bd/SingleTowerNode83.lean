import Q484.SignedFull.SinglePsiNode83
import Q484.HeightFull.ChosenTowerCut
import Q484.Scales.Absorption
import Q484.MovingCompare.Spaces
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion Q484.Scales Filter Q484.MovingCompare Q484.CompareFull.Split
set_option maxHeartbeats 1400000
theorem singleTowerNode83 (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W) (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n : ℕ)
    {I J : Type} [Fintype I] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
    {K : PsiAxis I → Type} [Fintype (Unit × P K)] (axis : Sigma K ≃ J)
    (z : I → ℚ) (b a u v d r : ℕ) (ha : b+8 ≤ a) (hu : a+4 ≤ u)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {α Ccut : ℝ} (hα : 0 ≤ α) (hα' : α ≤ exponent d (2*r)) (hc : 1 ≤ Ccut) :
    let ξ := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let cut := ⌈Ccut*precision α m (Δ i)⌉₊
    let P₀ := (m:ℝ)*(Δ i:ℝ)^(2*exponent d (2*r))
    (m:ℝ) ≤ P₀ ∧ P₀*R^(u+v+50) ≤ (m:ℝ)^2 ∧
    ∀ {F S : Type} [Field F] [CharZero F] (row col : J → I)
      (letter : S → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
      (∀ t, (letter t).totalDegree ≤ D) →
      (∀ (ψ : F →+* ℂ) t j, ‖ψ ((letter t).coeff j)‖ ≤ Real.exp G) →
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G + (bits:ℝ)*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
      ∀ (σ : F →ₐ[ℚ] ℂ) {L : ℕ} (x : MarkParam I J → Fin L), L ≤ m^5 → ∀ t,
      let series := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n row col
        (PowerSeries.map (algebraMap ℚ F) ξ) axis (letter t)
      let q := chosenPsiCut (chosenTotalTerms series) (chosenTotalCoeff series)
        chosenTotalIndex (fun i => algebraMap ℚ F (z i)) cut
      let p := MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval (fun j => gridNode F (x j))) q)
      (p.totalDegree : ℝ) ≤ P₀*R^u ∧ ∀ j, ‖p.coeff j‖ ≤ Real.exp (P₀*R^u) := by
  intro ξ
  filter_upwards [scale.m_top.eventually (@singlePsiNode83 E W T hw hflow n I J _ _ 5 a u v hu),
    scale.m_top.eventually (chosenTowerCut (ρ:=Unit × P K) z b a ha Ccut),
    scale.precision_square (exponent d (2*r)) ((u+v+50:ℕ):ℝ),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i node price square hΔ
  intro m R cut P₀
  have hbase : (m:ℝ) ≤ precision α m (Δ i) := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hΔ) (by positivity))
  have hpack : precision α m (Δ i) ≤ P₀ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hΔ)
      (mul_le_mul_of_nonneg_left hα' (by norm_num))) (Nat.cast_nonneg _)
  have hp := hbase.trans hpack
  rw [Real.rpow_natCast] at square
  refine ⟨hp,square,?_⟩
  intro F S _ _ row col letter D bits G hd hcoeff hd' hg σ L x hL t
  obtain ⟨hcut,hz,letters⟩ := price P₀ hp letter D G hd'
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg bits)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans hg) hd hcoeff hc
  have hcut' : (cut:ℝ) ≤ P₀*R^a :=
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left hpack (zero_le_one.trans hc)))).trans hcut
  exact node σ.toRingHom row col axis (letter t) (fun i => algebraMap ℚ F (z i)) cut x
    hp square hcut' (letters σ t).1 (letters σ t).2 hL (hz σ)
#print axioms singleTowerNode83
end Q484.Signed.Direct
