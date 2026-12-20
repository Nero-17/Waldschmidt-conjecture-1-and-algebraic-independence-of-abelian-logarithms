import Q484.SignedFull.SinglePsiNode83
import Q484.HeightFull.ChosenTowerCut
import Q484.Scales.Absorption
import Q484.MovingCompare.Spaces
namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height.MarkedProjection Q484.Crystal Q484.Smooth MvPolynomial
open Q484.HeightDisk Q484.Criterion Q484.Scales Filter Q484.MovingCompare Q484.CompareFull.Split
set_option maxHeartbeats 1400000
theorem singleTowerNodeGround83 (E : WeierstrassCurve ℚ) (W T : PowerSeries ℚ)
    (hw : LongWEquation E W) (hflow : PowerSeries.derivative (PowerSeries.X*T) =
      PowerSeries.subst (PowerSeries.X*T) (longField E W)) (n : ℕ)
    {I J : Type} [Fintype I] [Fintype (MarkParam I J)] [Nonempty (MarkParam I J)]
    {K : PsiAxis I → Type} [Fintype (Unit × P K)] (axis : Sigma K ≃ J)
    {B : Type} [Field B] [NumberField B] (z : I → B) (b a u v d r : ℕ) (ha : b+8 ≤ a) (hu : a+4 ≤ u)
    {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {α Ccut : ℝ} (hα : 0 ≤ α) (hα' : α ≤ exponent d (2*r)) (hc : 1 ≤ Ccut) :
    let ξ := scalarSeries (longX W⁻¹ T E.b₂)
    ∀ᶠ i in atTop, let m := seq i
    let R := smoothR m
    let cut := ⌈Ccut*precision α m (Δ i)⌉₊
    let P₀ := (m:ℝ)*(Δ i:ℝ)^(2*exponent d (2*r))
    (m:ℝ) ≤ P₀ ∧ P₀*R^(u+v+50) ≤ (m:ℝ)^2 ∧
    ∀ {F S : Type} [Field F] [CharZero F] [Algebra B F] (row col : J → I)
      (letter : S → MvPolynomial (Unit × P K) F) (D bits : ℕ) (G : ℝ),
      (∀ t, (letter t).totalDegree ≤ D) →
      (∀ (ψ : F →+* ℂ) t j, ‖ψ ((letter t).coeff j)‖ ≤ Real.exp G) →
      (D:ℝ) ≤ (m:ℝ)*R^(b+7) → G + (bits:ℝ)*Real.log 2 ≤ (m:ℝ)*R^(b+7) →
      ∀ (σ : F →ₐ[ℚ] ℂ) {L : ℕ} (x : MarkParam I J → Fin L), L ≤ m^5 → ∀ t,
      let series := psiChartSeries (algebraMap ℚ F (E.c₄/12)) n row col
        (PowerSeries.map (algebraMap ℚ F) ξ) axis (letter t)
      let q := chosenPsiCut (chosenTotalTerms series) (chosenTotalCoeff series)
        chosenTotalIndex (fun i => algebraMap B F (z i)) cut
      let p := MvPolynomial.map σ.toRingHom (MvPolynomial.map (eval (fun j => gridNode F (x j))) q)
      (p.totalDegree : ℝ) ≤ P₀*R^u ∧ ∀ j, ‖p.coeff j‖ ≤ Real.exp (P₀*R^u) := by
  classical
  intro ξ
  obtain ⟨bound, hb⟩ := (Set.finite_range
    (fun t : (B →ₐ[ℚ] ℂ) × I => ‖t.1 (z t.2)‖)).bddAbove
  filter_upwards [scale.m_top.eventually (@singlePsiNode83 E W T hw hflow n I J _ _ 5 a u v hu),
    scale.m_top.eventually (chosenTowerCut (ρ:=Unit × P K) (fun _ : I => (0 : ℚ)) b a ha Ccut),
    scale.precision_square (exponent d (2*r)) ((u+v+50:ℕ):ℝ),
    scale.D_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.m_top.eventually (eventually_ge_atTop ⌈bound⌉₊)] with i node price square hΔ hm hm' 
  intro m R cut P₀
  have hbase : (m:ℝ) ≤ precision α m (Δ i) := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hΔ) (by positivity))
  have hpack : precision α m (Δ i) ≤ P₀ := mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hΔ)
      (mul_le_mul_of_nonneg_left hα' (by norm_num))) (Nat.cast_nonneg _)
  have hp := hbase.trans hpack
  rw [Real.rpow_natCast] at square
  refine ⟨hp,square,?_⟩
  intro F S _ _ _ row col letter D bits G hd hcoeff hd' hg σ L x hL t
  obtain ⟨hcut,_,letters⟩ := price P₀ hp letter D G hd'
    ((le_add_of_nonneg_right (mul_nonneg (Nat.cast_nonneg bits)
      (Real.log_nonneg (by norm_num : (1:ℝ) ≤ 2)))).trans hg) hd hcoeff hc
  have hcut' : (cut:ℝ) ≤ P₀*R^a :=
    (Nat.cast_le.mpr (Nat.ceil_mono (mul_le_mul_of_nonneg_left hpack (zero_le_one.trans hc)))).trans hcut
  have hz (j : I) : ‖σ (algebraMap B F (z j))‖ ≤ (m:ℝ)^5 := by
    let τ : B →ₐ[ℚ] ℂ := {
      toRingHom := σ.toRingHom.comp (algebraMap B F)
      commutes' := by intro x; simp }
    have hm1 : (1:ℝ) ≤ (m:ℝ) := by exact_mod_cast (show 1 ≤ m from hm)
    exact (hb (Set.mem_range_self (τ,j))).trans ((Nat.le_ceil bound).trans
      ((Nat.cast_le.mpr hm').trans (le_self_pow₀ hm1 (by decide : 5 ≠ 0))))
  exact node σ.toRingHom row col axis (letter t) (fun i => algebraMap B F (z i)) cut x
    hp square hcut' (letters σ t).1 (letters σ t).2 hL hz
#print axioms singleTowerNodeGround83
end Q484.Signed.Direct
