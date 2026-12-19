import Q484.CrystalFull.JetEndpoint
import Q484.CrystalFull.JetCentralTransport

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I ι K F : Type*} [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem jetEndpoint_eval {ρ δ M A : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (u : K) (hu : ‖u‖ < ρ) (g : I → MvPowerSeries (Option σ) K)
    (P : MvPolynomial I K) (ha : 1 ≤ A) (hp : ∀ i, ‖P.coeff i‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A) :
    jetEndpoint u (MvPolynomial.eval₂ C g P) =
      MvPolynomial.eval₂ C (jetEndpoint u ∘ g) P :=
  (jetEndpoint_change hr hd u hu _ (JetRadius.eval P g ha hp hg)).unique
    (jetEndpoint_polynomial u g (fun i => jetEndpoint_change hr hd u hu _ (hg i)) P)

variable [Field F] [CharZero F]

theorem jetEndpoint_precision (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (P : MvPolynomial (HorizontalCoordinates ι) F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) F)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) F) Δ)⁻¹)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    {B L c precision : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ (2:ℝ)^B)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (MvPowerSeries.map φ (g i)) ((2:ℝ)^L))
    (hδ : δ⁻¹ ≤ (2:ℝ)^L) (u : F) (hu : ‖φ u‖ < ρ) (hu' : ‖φ u‖ / ρ ≤ (2:ℝ)^(-c))
    (degree J H : ℕ) (hdeg : P.totalDegree ≤ degree)
    (order : ⌈(B + L*((degree:ℝ)+J) + 40*precision)/c⌉₊ ≤ H)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂ C (jetEndpoint (φ u) ∘ (MvPowerSeries.map φ ∘ g))
        (MvPolynomial.map φ P)) -
      φ (coeff (d.mapDomain some) (MvPolynomial.aeval (g ∘ Sum.inl)
        (centralTransport Δ D P u H)))‖ ≤ (2:ℝ)^(-40*precision) := by
  have h : (d.mapDomain some) none = 0 := by
    have e := congrArg (fun q : Option σ →₀ ℕ => q none) (jetSlice_index d 0)
    simpa using e.symm
  have bound := centralTransport_precision φ hr hd hd' Δ hΔ D P g hX hw flow hl hc
    hp hg hδ u hu hu' degree J H hdeg order (d.mapDomain some) h hj
  simp only [map_jetLayer] at bound
  rw [← jetEndpoint_eval hr hd (φ u) hu (MvPowerSeries.map φ ∘ g) (MvPolynomial.map φ P)
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hl)
    (fun i => by rw [MvPolynomial.coeff_map]; exact hp i) hg]
  exact bound

end Q484.CrystalFull
