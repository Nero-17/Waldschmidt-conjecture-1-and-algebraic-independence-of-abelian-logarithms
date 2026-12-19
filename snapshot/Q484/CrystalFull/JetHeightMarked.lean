import Q484.CrystalFull.JetTransportMarked
import Q484.CrystalFull.JetHeightStandard

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K Ω G : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [Fintype σ] [Fintype ι] [Field Ω] [CharZero Ω]
  [Algebra K Ω] [AddCommGroup G]

theorem jetStandardTransport_marked (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (U V : Polynomial F) (hΔ : (U^3-27*V^2).eval 0 ≠ 0)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    :
    let r := jetStandardBase (σ := σ) φ U V hΔ
    (∀ i, JetSeriesBound ρ A (r.w i)) → JetSeriesBound ρ A r.c →
    ∃ E : ℕ, ∀ (z : ι × Fin 3 → PowerSeries K)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (q : ∀ i, JetMarkedSection K Ω G (z (i,0)) (z (i,1)) (z (i,2))
      (a i).c.val r.B r.α r.β)
    (hc : ∀ i, (a i).c.val = r.c)
    (hl : ∀ i, (a i).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a i).L)
    (zero : ∀ ij, JetSeriesBound ρ A (z ij))
    (dirs : ∀ i j k, JetSeriesBound ρ A
      (jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) k))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (z i) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (z i) * (φ u)^n) =
      constantCoeff (S i)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (jetStandardTransport U V f u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  intro r base c
  exact jetTransport_marked (ι := ι) (Ω := Ω) (G := G) φ hr _ hΔ r ha hp base c

end Q484.CrystalFull
