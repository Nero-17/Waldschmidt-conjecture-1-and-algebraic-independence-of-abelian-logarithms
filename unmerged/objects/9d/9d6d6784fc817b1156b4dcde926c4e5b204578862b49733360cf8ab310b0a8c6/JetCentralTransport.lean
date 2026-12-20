import Q484.CrystalFull.JetConnection
import Q484.CrystalFull.JetDegree
import Q484.CrystalFull.JetSpecialize
import Q484.CrystalFull.JetCentralEval

namespace Q484.CrystalFull
open MvPowerSeries
variable {ι σ F K : Type*} [Field F] [CharZero F]

noncomputable def centralTransport (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (P : MvPolynomial (HorizontalCoordinates ι) F) (u : F) (H : ℕ) :
    MvPolynomial (ι × Fin 3) F :=
  jetSpecialize (Δ.eval 0)⁻¹ (transportPolynomial D P u H)

theorem centralTransport_degree [Finite ι] (Δ : Polynomial F)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F)) :
    ∃ k : ℕ, ∀ (P : MvPolynomial (HorizontalCoordinates ι) F) (u : F) (H : ℕ),
      (centralTransport Δ D P u H).totalDegree ≤ P.totalDegree + H*k := by
  obtain ⟨k,hk⟩ := (Set.finite_range
    (fun i => (D (MvPolynomial.X i)).totalDegree)).bddAbove
  refine ⟨k,fun P u H => (jetSpecialize_degree _ _).trans
    (transportPolynomial_degree D (fun i => ?_) P u H)⟩
  exact (hk (Set.mem_range_self i)).trans (Nat.le_add_left _ _)

theorem centralTransport_coeff (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) F)
    (hu : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) F) Δ)⁻¹)
    (P : MvPolynomial (HorizontalCoordinates ι) F) (u : F) (H : ℕ)
    (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (MvPolynomial.aeval (g ∘ Sum.inl) (centralTransport Δ D P u H)) =
    coeff d (MvPolynomial.aeval g (transportPolynomial D P u H)) := by
  rw [centralTransport,jetSpecialize_aeval]
  symm
  refine jetCentralEval _ _ ?_ _ d hd
  intro i m hm
  rcases i with i | b
  · rfl
  cases b
  · rw [hu,jetCentralX m hm]
    exact (map_zero _).symm
  · rw [hw]
    exact jetCentralInv Δ hΔ m hm

variable [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem centralTransport_precision (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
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
    (d : Option σ →₀ ℕ) (h : d none = 0) (hj : d.degree ≤ J) :
    ‖(∑' n, φ (jetLayer P g d u n)) -
      φ (coeff d (MvPolynomial.aeval (g ∘ Sum.inl) (centralTransport Δ D P u H)))‖ ≤
      (2:ℝ)^(-40*precision) := by
  rw [centralTransport_coeff Δ hΔ D g hX hw P u H d h]
  exact transportPolynomial_precision φ hr hd hd' D P g flow hl hc hp hg hδ u hu hu'
    degree J H hdeg order d h hj

end Q484.CrystalFull
