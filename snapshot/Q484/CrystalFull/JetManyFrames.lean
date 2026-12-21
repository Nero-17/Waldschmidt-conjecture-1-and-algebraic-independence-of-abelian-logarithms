import Q484.CrystalFull.JetShiftComparison
namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]


def JetManyFrames (φ : F →+* K) (A B : Polynomial F) (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (ρ N : ℝ) (M : F → (PowerSeries R →+* K) → Matrix (Fin 2) (Fin 2) K) : Prop :=
    let r := jetStandardBase (σ:=σ) φ A B h
    ∃ Q D : ℝ, ∀ (u : F), ‖φ u‖ < ρ → ∀ e : PowerSeries R →+* K,
      (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) →
      ∀ ξ : σ → Fin 2 → K, (∀ t k, ‖ξ t k‖ ≤ N) →
      ∃ a : JetFrameData σ K (φ u), a.ξ = ξ ∧ a.B = M u e ∧ a.c.val = r.c ∧
      a.L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * a.L ∧
      (∀ b k (n : ℕ), 0 < n → ‖PowerSeries.coeff n (a.L b k)‖ ≤ Q*n) ∧
      ∀ t b, ‖(a.B *ᵥ a.ξ t) b‖ ≤ D

set_option maxHeartbeats 1100000 in
theorem jetManyFrames_of_system (φ : F →+* K) (A B : Polynomial F)
    (h : (A^3-27*B^2).eval 0 ≠ 0)
    (i : R →+* K) (hi : ∀ a, ‖i a‖ ≤ 1)
    {ρ p q N : ℝ} (hr : 0 < ρ) (hr' : ρ < 1) (hp : 1 < p)
    (Δ c₄ : Polynomial R) (hΔ : IsUnit (Δ.eval 0)) (he : (A^3-27*B^2).map φ = Δ.map i)
    (hc₄ : Polynomial.C (12:K) * A.map φ = c₄.map i)
    {τ : Type*} [Fintype τ]
    (P W : Matrix (Fin 2) (Fin 2) (MvPowerSeries τ K))
    (a v : τ → K) {s : ℝ} (hq : 1 ≤ q) (hs : 0 ≤ s) (hs' : s < 1)
    (ha : ∀ t, ‖a t‖ ≤ s) (hv : ∀ t, ‖v t‖ ≤ 1)
    (hP : ∀ i j d, ‖coeff d (P i j)‖ ≤ max 1 (q*d.degree))
    (hW : ∀ i j d, ‖coeff d (W i j)‖ ≤ max 1 (q*d.degree))
    (inv : P.map (Q484.Crystal.traceTransportValue a) * W.map (Q484.Crystal.traceTransportValue a) = 1)
    (b₂ : PowerSeries R)
    (c U V : MvPolynomial τ K)
    (sys : ∀ k, MvPolynomial.aeval (X : τ → MvPowerSeries τ K) (U^3-27*V^2) • P.map (pderiv k) =
      (jetShiftNumerator c U V k).map (MvPolynomial.aeval (X : τ → MvPowerSeries τ K)) * P)
    (hc : MvPolynomial.aeval (jetShiftLine a v) c = jetLongSeries i b₂)
    (hU : MvPolynomial.aeval (jetShiftLine a v) U =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (A.map φ))
    (hV : MvPolynomial.aeval (jetShiftLine a v) V =
      Polynomial.aeval (PowerSeries.X : PowerSeries K) (B.map φ))
    (last : ∀ u : F, ‖φ u‖ < ρ →
      P.map (Q484.Crystal.traceTransportValue (a+φ u•v)) *
        W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) = 1) :

    JetManyFrames (σ:=σ) φ A B h i ρ N (fun u e =>
      Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (e b₂/12))) := by
  let r := jetStandardBase (σ:=σ) φ A B h
  have flow := jetShiftStandard_ode (σ:=σ) φ A B h P a v hq hs hs' ha hv hP c U V sys hU hV
  rw [hc] at flow

  let D := max ‖(12:K)⁻¹‖ (q/(1-s)^2*‖(12:K)⁻¹‖)
  let Q := D*(q/(1-s)^2)*D
  refine ⟨2*Q,Q/(1-ρ)^2*N,?_⟩
  intro u hu e es ξ hξ
  have conv : jetLongSeries i b₂ ∈ jetConvergent (φ u) := by
    apply jetShiftConvergent (φ u) (hu.trans hr') _ (q:=‖(12:K)⁻¹‖)
    intro n
    have bound := jetLong_bound i hi zero_lt_one le_rfl b₂ n
    rw [one_pow,mul_one] at bound
    exact bound.trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have ec : jetAt (φ u) ⟨jetLongSeries i b₂,conv⟩ = e b₂/12 := by
    rw [jetAt_apply,div_eq_mul_inv,← (es b₂).tsum_eq,← tsum_mul_right]
    apply tsum_congr
    intro n
    change PowerSeries.coeff n (jetLongSeries i b₂) * _ = _
    rw [jetLongSeries,PowerSeries.coeff_mul_C,PowerSeries.coeff_map,mul_right_comm]
  have bound := (jetShiftGauge_normalized i hi b₂ P W a v hq hs hs' ha hv hP hW inv).2.1
  let L := jetShiftShort P W a v (jetLongSeries i b₂)
  have cv := fun j k => jetShiftConvergent (φ u) (hu.trans hr') (L j k) (bound j k)
  have endpt := jetShiftShort_inverse P W a v hq hs hs' ha hv hP (φ u) (hu.trans hr')
    (jetLongSeries i b₂) conv cv (mul_eq_one_comm.mp inv) (last u hu)
  rw [jetLong_constant,ec] at endpt

  have hc' : r.c ∈ jetConvergent (φ u) := by
    apply jetShiftConvergent (φ u) (hu.trans hr') r.c (q := ‖(24:K)⁻¹‖)
    intro n
    have hn := (jetStandard_integral (σ:=σ) φ A B h i hi zero_lt_one le_rfl Δ c₄ hΔ he hc₄).2 n
    rw [one_pow,mul_one] at hn
    exact hn.trans (le_mul_of_one_le_right (norm_nonneg _) (le_add_of_nonneg_left (Nat.cast_nonneg n)))
  have hl := jetShiftShort_flow P W a v _ _ _ _ flow
  have init := jetShiftShort_init P W a v (jetLongSeries i b₂) hq hs hs' ha hP inv
  let z : jetConvergent (φ u) := ⟨r.c,hc'⟩
  exact ⟨jetShiftFrame (φ u) (hu.trans hr') L hl init bound z ξ, rfl, endpt, rfl, hl,
    fun j k => jetShiftPositive (L j k) (bound j k),
    jetShiftGauge_frame (φ u) hu.le hr' L hl init bound z ξ hξ⟩
end Q484.CrystalFull
