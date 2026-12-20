import Q484.Katz.Entry77CutPrecision
namespace Q484.Katz
open Q484.CrystalFull Matrix
variable {σ F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K] [Fintype σ]

theorem entry77CutLinear {φ : F →+* K} {A B : Polynomial F} {h : (A^3-27*B^2).eval 0 ≠ 0}
    {i : R →+* K} {ρ N : ℝ} {M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K}
    (frames : JetManyFrames (σ:=σ) φ A B h i ρ N M)
    (u : F) (hu : ‖φ u‖ < ρ) (hr' : ρ < 1) (e : PowerSeries R →+* K)
    (es : ∀ s, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s))
    (Bp : Matrix (Fin 2) (Fin 2) K) (eq : M u e = Bp) (hn : 0 ≤ N) :
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ a : JetFrameData σ K (φ u), a.B = Bp ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      Bp⁻¹ * Bp = 1 ∧ jetEndpointMatrix (φ u) a.L a.conv = Bp⁻¹ ∧
      (∀ δ : ℝ, 0 < δ → ∀ᶠ n : ℕ in Filter.atTop, ∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) n j k‖ ≤ δ) ∧
      ∃ C : ℝ, 0 < C ∧ ∀ (scale localM : ℝ), 0 ≤ scale → 0 ≤ localM →
      ∀ n : ℕ, ⌈C*(1+scale+localM)⌉₊ ≤ n →
      ∀ j k, ‖Bp⁻¹ j k - entry77Cut a.L (φ u) (n+1) j k‖ ≤ (2:ℝ)^(-40*scale-localM) := by
  intro r
  obtain ⟨a,ha,ode,inv,he,Q,cut⟩ := entry77CutPrecision frames u hu hr' e es Bp eq hn
  refine ⟨a,ha,ode,inv,he,?_,?_⟩
  · intro δ hd
    rw [← he]
    apply Filter.eventually_all.mpr
    intro j
    apply Filter.eventually_all.mpr
    intro k
    have hs : Summable (jetEndpointTerm (φ u) (a.L j k)) := a.conv j k
    filter_upwards [Metric.tendsto_nhds.mp hs.hasSum.tendsto_sum_nat δ hd] with n hn'
    rw [dist_comm,dist_eq_norm] at hn'
    exact hn'.le
  
  have hr := (norm_nonneg _).trans_lt hu
  let x := (‖φ u‖ / ρ + 1)/2
  have hx : 0 < x := by unfold x; positivity
  have hratio : ‖φ u‖ / ρ < 1 := (div_lt_one hr).mpr hu
  have hx' : x < 1 := by unfold x; linarith
  let c := -Real.logb 2 x
  have hc : 0 < c := neg_pos.mpr (by
    rw [Real.logb]
    exact div_neg_of_neg_of_pos (Real.log_neg hx hx') (Real.log_pos (by norm_num)))
  have ratio : ‖φ u‖ / ρ ≤ (2:ℝ)^(-c) := by
    unfold c
    rw [neg_neg, Real.rpow_logb (by norm_num : (0:ℝ)<2) (by norm_num) hx]
    unfold x
    linarith
  obtain ⟨m,hm⟩ := pow_unbounded_of_one_lt Q (by norm_num : (1:ℝ)<2)
  have hH : Q ≤ (2:ℝ)^(m:ℝ) := by rw [Real.rpow_natCast]; exact hm.le
  refine ⟨((m:ℝ)+40)/c,by positivity,?_⟩
  intro scale localM hs hl n hn'
  apply cut m c hH hc ratio scale localM n
  apply le_trans _ hn'
  apply Nat.ceil_mono
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ hc.le
  nlinarith [mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hs, mul_nonneg (Nat.cast_nonneg (α:=ℝ) m) hl]
#print axioms entry77CutLinear
end Q484.Katz
