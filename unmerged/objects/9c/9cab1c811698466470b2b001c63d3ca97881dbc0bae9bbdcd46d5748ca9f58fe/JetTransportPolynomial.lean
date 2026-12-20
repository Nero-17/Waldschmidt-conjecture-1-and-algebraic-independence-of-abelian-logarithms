import Q484.CrystalFull.JetDerivation
import Q484.CrystalFull.JetCommonPrecision

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I F K : Type*} [Field F] [CharZero F]

noncomputable def transportPolynomial (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (P : MvPolynomial I F) (u : F) (H : ℕ) : MvPolynomial I F :=
  ∑ n ∈ Finset.range (H+1), MvPolynomial.C (u^n / (n.factorial : F)) * D^[n] P

theorem transportPolynomial_coeff (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (g : I → MvPowerSeries (Option σ) F)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    (P : MvPolynomial I F) (d : Option σ →₀ ℕ) (hd : d none = 0) (u : F) (H : ℕ) :
    coeff d (MvPolynomial.aeval g (transportPolynomial D P u H)) = finiteJet P g d u H := by
  unfold transportPolynomial finiteJet
  rw [map_sum,map_sum]
  apply Finset.sum_congr rfl
  intro n _
  rw [jetLayer_eq_iterated D g flow P d hd u n,map_mul,MvPolynomial.aeval_C]
  exact coeff_C_mul _ _ _

variable [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem transportPolynomial_precision (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (D : Derivation F (MvPolynomial I F) (MvPolynomial I F))
    (P : MvPolynomial I F) (g : I → MvPowerSeries (Option σ) F)
    (flow : ∀ i, pderiv none (g i) = MvPolynomial.aeval g (D (MvPolynomial.X i)))
    {B L c precision : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ (2:ℝ)^B)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (MvPowerSeries.map φ (g i)) ((2:ℝ)^L))
    (hδ : δ⁻¹ ≤ (2:ℝ)^L) (u : F) (hu : ‖φ u‖ < ρ) (hu' : ‖φ u‖ / ρ ≤ (2:ℝ)^(-c))
    (degree J H : ℕ) (hdeg : P.totalDegree ≤ degree)
    (order : ⌈(B + L*((degree:ℝ)+J) + 40*precision)/c⌉₊ ≤ H)
    (d : Option σ →₀ ℕ) (h : d none = 0) (hj : d.degree ≤ J) :
    ‖(∑' n, φ (jetLayer P g d u n)) -
      φ (coeff d (MvPolynomial.aeval g (transportPolynomial D P u H)))‖ ≤
      (2:ℝ)^(-40*precision) := by
  rw [transportPolynomial_coeff D g flow P d h]
  exact finiteJet_precision φ hr hd hd' P g hl hc hp hg hδ u hu hu' degree J H hdeg order d h hj

end Q484.CrystalFull
