import Q484.CrystalFull.JetShiftNormalized
import Q484.CrystalFull.JetShiftStandardODE
import Q484.CrystalFull.JetShiftShortEndpoint

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K R : Type*} [CommRing R] [Field F] [CharZero F]
    [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]
    [Fintype σ] [Fintype ι]

set_option maxHeartbeats 1100000 in
theorem jetShiftComparison (φ : F →+* K) (A B : Polynomial F)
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
    let r := jetStandardBase (σ := σ) φ A B h
    ∃ E : ℕ, ∀ (u : F) (hu : ‖φ u‖ < ρ),
    ∃ e : PowerSeries R →+* K, e PowerSeries.X = φ u ∧
    (∀ s : PowerSeries R, HasSum (fun n : ℕ => i (PowerSeries.coeff n s) * (φ u)^n) (e s)) ∧
    ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (a₁ a₃ : PowerSeries R) (x y b : ι → PowerSeries R) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (ξ : ι → σ → Fin 2 → K)
    (mark : ∀ j, let z := jetLongNumerator a₁ a₃ b₂ (x j) (y j) (b j); Nonempty (JetMarkedSection K Ω G (jetLongSeries i (z 0))
      (jetLongSeries i (z 1)) (jetLongSeries i (z 2)) r.c r.B r.α r.β))
    (hξ : ∀ j t k, ‖ξ j t k‖ ≤ N),
    let comparison := Q484.Crystal.traceGauge (-(i (PowerSeries.constantCoeff b₂)/12)) *
      P.map (Q484.Crystal.traceTransportValue a) *
      (W.map (Q484.Crystal.traceTransportValue (a+φ u•v)) * Q484.Crystal.traceGauge (e b₂/12))
    let T := jetPointFamily (jetLongAt (i.comp PowerSeries.constantCoeff) a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval 0)/2) (fun j k => comparison *ᵥ ξ j k)
    let S := jetPointFamily (jetLongAt e a₁ a₃ b₂ x y b)
      (fun _ => φ (A.eval u)/2) ξ
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport A B f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r
  have flow := jetShiftStandard_ode (σ:=σ) φ A B h P a v hq hs hs' ha hv hP c U V sys hU hV
  rw [hc] at flow
  obtain ⟨E,hE⟩ := jetShiftNormalized (σ:=σ) (ι:=ι) (N:=N)
    φ A B h i hi hr hr' hp Δ c₄ hΔ he hc₄ P W a v hq hs hs' ha hv hP hW inv b₂ flow
  refine ⟨E,fun u hu => ?_⟩
  obtain ⟨e,ex,es,estimate⟩ := hE u hu
  refine ⟨e,ex,es,?_⟩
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
    (jetLongSeries i b₂) conv cv (Matrix.mul_eq_one_comm.mp inv) (last u hu)
  rw [jetLong_constant,ec] at endpt
  intro Ω G _ _ _ _ a₁ a₃ x y b J H d hj f ξ mark hξ
  have result := estimate Ω G a₁ a₃ x y b J H d hj f ξ mark hξ
  dsimp only at result
  rw [endpt] at result
  exact result

end Q484.CrystalFull
