import Q484.ChartFull.Scaled
import Q484.ChartFull.RoundPhase

namespace Q484.ChartPhysical
open Q484.Arch Q484.Scales Q484.ChartFull Q484.Readout MvPolynomial Filter
set_option maxHeartbeats 1500000

theorem mixedSourceRound {σ F Λ Y : Type} [Fintype σ] [Field F]
    (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
    (P Z : Λ → MvPolynomial σ ℂ) (M bits D : ℕ)
    (hd : ∀ w, (P w).totalDegree + M * (Z w).totalDegree ≤ D)
    {B R W : ℝ} (hB : 0 ≤ B) (hW : 1 ≤ W)
    (hP : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (P w)‖ ≤ B)
    (hZ : ∀ w z, (∀ j, ‖z j‖ = 1) → ‖eval z (Z w)‖ ≤ R)
    (z : Y → σ → ℂ) (f : Λ → Y → ℂ) (K : Λ → ℝ)
    (good : ∀ w y,
      (∀ j, ‖z y j‖ ≤ W) ∧ ‖eval (z y) (P w) - f w y‖ ≤ K w * (1/2:ℝ)^M ∧
      8 * ‖eval (z y) (Z w)‖ ≤ (M : ℝ) ∧
      2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
        (K w * Real.exp ‖eval (z y) (Z w)‖ + 2 * ‖f w y‖) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2)) :
    ∃ q : Λ → MvPolynomial σ F, ∀ w, (q w).totalDegree ≤ D ∧
      (∀ e, ∃ l n : ℤ, (2 : F) ^ bits * (q w).coeff e = (l : F) + (n : F) * i) ∧
      (∀ τ : F →+* ℂ, (∑ e ∈ (q w).support, ‖τ ((q w).coeff e)‖) ≤
        ((D : ℝ) + 1) ^ Fintype.card σ * (B * Real.exp R + 2 / (2 : ℝ) ^ bits)) ∧
      ∀ y, ‖eval (z y) (MvPolynomial.map ρ (q w)) -
        f w y * Complex.exp (eval (z y) (Z w))‖ ≤ (1/2:ℝ)^(M/2) := by
  classical
  choose q hdeg hden hmass herr using fun w =>
    chart_polynomial ρ i hi (P w) (Z w) M bits D (hd w) hB hW (hP w) (hZ w)
  refine ⟨q, fun w => ⟨hdeg w,hden w,hmass w,?_⟩⟩
  intro y
  obtain ⟨hw,he,hz,hcost⟩ := good w y
  obtain ⟨h₁,h₂,h₃⟩ := directChartError (show (0:ℝ) < 1 by norm_num) M _ _ he
  exact (herr w _ _ _ _ 1 (K w) hw zero_lt_one h₁ h₂ hz h₃).trans hcost

theorem mixedSourceRoundScale {m D₀ : ℕ → ℕ} (h : PaperScale m D₀)
    {σ : Type} [Fintype σ] (C w d : ℕ)
    {A L : ℝ} (hA : 0 ≤ A) (hL : 0 ≤ L) :
    ∀ᶠ j in atTop,
    let R := smoothR (m j)
    let M := ⌈(m j:ℝ)*R^((d+1:ℕ):ℝ)⌉₊
    let D := C*(M+1)
    let bits := D * (Fintype.card σ + w * ⌈Real.logb 2 R⌉₊) + 1 + M/2 + 1
    let W := R^w
    (bits:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
    ∀ {F : Type} [Field F] (ρ : F →+* ℂ) (i : F) (hi : ρ i = Complex.I)
      {Λ Y : Type} (P Z : Λ → MvPolynomial σ ℂ)
      (_ : ∀ u, (P u).totalDegree + M * (Z u).totalDegree ≤ D)
      (_ : ∀ u z, (∀ l, ‖z l‖ = 1) → ‖eval z (P u)‖ ≤ Real.exp (A*M))
      (_ : ∀ u z, (∀ l, ‖z l‖ = 1) → ‖eval z (Z u)‖ ≤ L*m j)
      (z : Y → σ → ℂ) (f : Λ → Y → ℂ) (K : Λ → ℝ)
      (_ : ∀ u y,
        (∀ l, ‖z y l‖ ≤ W) ∧ ‖eval (z y) (P u) - f u y‖ ≤ K u * (1/2:ℝ)^M ∧
        8 * ‖eval (z y) (Z u)‖ ≤ (M : ℝ) ∧
        2 / (2 : ℝ) ^ bits * (((D : ℝ) + 1) ^ Fintype.card σ * W ^ D) +
          (K u * Real.exp ‖eval (z y) (Z u)‖ + 2 * ‖f u y‖) * (1 / 2 : ℝ) ^ M ≤ (1/2:ℝ)^(M/2)),
      ∃ q : Λ → MvPolynomial σ F, ∀ u, ((q u).totalDegree:ℝ) ≤ (m j:ℝ)*R^(d+3) ∧
        (∀ e, ∃ l t : ℤ, (2 : F) ^ bits * (q u).coeff e = (l : F) + (t : F) * i) ∧
        (∀ τ : F →+* ℂ, Real.log (1 + ∑ e ∈ (q u).support, ‖τ ((q u).coeff e)‖) ≤ (m j:ℝ)*R^(d+3)) ∧
        ∀ y, ‖eval (z y) (MvPolynomial.map ρ (q u)) -
          f u y * Complex.exp (eval (z y) (Z u))‖ ≤ (1/2:ℝ)^(M/2) := by
  filter_upwards [h.m_top.eventually (roundScale C (Fintype.card σ) w d hA hL),
    (smooth_top.comp h.m_top).eventually (eventually_ge_atTop 1)] with j hc hr
  intro R M D bits W
  obtain ⟨hD,hbits,hlog⟩ := hc
  refine ⟨hbits,?_⟩
  intro F _ ρ i hi Λ Y P Z hdeg hp hz z f K hg
  have hr1 : 1 ≤ R := hr
  obtain ⟨q,hq⟩ := mixedSourceRound ρ i hi P Z M bits D hdeg (Real.exp_pos _).le
    (show 1 ≤ W from one_le_pow₀ hr1) hp hz z f K hg
  refine ⟨q,fun u => ?_⟩
  obtain ⟨hu,hdn,hm,he⟩ := hq u
  exact ⟨(Nat.cast_le.mpr hu).trans hD, hdn,fun τ => hlog _ (by positivity) (hm τ),he⟩

end Q484.ChartPhysical
