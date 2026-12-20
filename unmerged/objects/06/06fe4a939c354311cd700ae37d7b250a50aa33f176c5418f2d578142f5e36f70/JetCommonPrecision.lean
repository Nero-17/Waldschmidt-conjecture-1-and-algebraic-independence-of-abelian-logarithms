import Q484.CrystalFull.JetCommon
namespace Q484.CrystalFull
open MvPowerSeries

variable {σ I F K : Type*} [CommRing F] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem finiteJet_precision (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ) (hd : 0 < δ)
    (hd' : δ ≤ 1) (P : MvPolynomial I F) (g : I → MvPowerSeries (Option σ) F)
    {B L c precision : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ (2:ℝ)^B)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (MvPowerSeries.map φ (g i)) ((2:ℝ)^L))
    (hδ : δ⁻¹ ≤ (2:ℝ)^L) (u : F) (hu : ‖φ u‖ < ρ) (hu' : ‖φ u‖ / ρ ≤ (2:ℝ)^(-c))
    (D J H : ℕ) (hdeg : P.totalDegree ≤ D)
    (order : ⌈(B + L*((D:ℝ)+J) + 40*precision)/c⌉₊ ≤ H)
    (d : Option σ →₀ ℕ) (h : d none = 0) (hj : d.degree ≤ J) :
    ‖(∑' n, φ (jetLayer P g d u n)) - φ (finiteJet P g d u H)‖ ≤ (2:ℝ)^(-40*precision) := by
  have hm : (MvPolynomial.map φ P).totalDegree ≤ D := by
    apply le_trans _ hdeg
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hm
    exact MvPolynomial.mem_support_iff.mpr fun he => hm (by rw [he,map_zero])
  simp only [map_finiteJet,map_jetLayer]
  exact transportJetPrecision hr hd hd' (MvPolynomial.map φ P) (MvPowerSeries.map φ ∘ g)
    hl hc (fun m => by rw [MvPolynomial.coeff_map]; exact hp _) hg hδ (φ u) hu hu'
    D J H hm order d h hj

end Q484.CrystalFull
