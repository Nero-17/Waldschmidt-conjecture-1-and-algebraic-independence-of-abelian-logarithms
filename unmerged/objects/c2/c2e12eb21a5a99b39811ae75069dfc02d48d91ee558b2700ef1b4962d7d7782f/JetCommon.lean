import Q484.CrystalFull.JetPrecision

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ I F K : Type*} [CommRing F]

noncomputable def jetLayer (P : MvPolynomial I F) (g : I → MvPowerSeries (Option σ) F)
    (d : Option σ →₀ ℕ) (u : F) (n : ℕ) : F :=
  coeff (d + Finsupp.single none n) (MvPolynomial.eval₂ C g P) * u^n

noncomputable def finiteJet (P : MvPolynomial I F) (g : I → MvPowerSeries (Option σ) F)
    (d : Option σ →₀ ℕ) (u : F) (H : ℕ) : F :=
  ∑ n ∈ Finset.range (H+1), jetLayer P g d u n

theorem jetMapEval [CommRing K] (φ : F →+* K) (P : MvPolynomial I F)
    (g : I → MvPowerSeries (Option σ) F) :
    MvPowerSeries.map φ (MvPolynomial.eval₂ C g P) =
      MvPolynomial.eval₂ C (MvPowerSeries.map φ ∘ g) (MvPolynomial.map φ P) := by
  change MvPowerSeries.map φ (MvPolynomial.eval₂Hom C g P) =
    MvPolynomial.eval₂Hom C (MvPowerSeries.map φ ∘ g) (MvPolynomial.map φ P)
  induction P using MvPolynomial.induction_on with
  | C a => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp => simp only [map_mul,hp]; simp

theorem map_jetLayer [CommRing K] (φ : F →+* K) (P : MvPolynomial I F)
    (g : I → MvPowerSeries (Option σ) F) (d : Option σ →₀ ℕ) (u : F) (n : ℕ) :
    φ (jetLayer P g d u n) =
      jetLayer (MvPolynomial.map φ P) (MvPowerSeries.map φ ∘ g) d (φ u) n := by
  unfold jetLayer
  rw [map_mul,map_pow,← MvPowerSeries.coeff_map,jetMapEval]

theorem map_finiteJet [CommRing K] (φ : F →+* K) (P : MvPolynomial I F)
    (g : I → MvPowerSeries (Option σ) F) (d : Option σ →₀ ℕ) (u : F) (H : ℕ) :
    φ (finiteJet P g d u H) =
      finiteJet (MvPolynomial.map φ P) (MvPowerSeries.map φ ∘ g) d (φ u) H := by
  simp only [finiteJet,map_sum,map_jetLayer]

end Q484.CrystalFull

