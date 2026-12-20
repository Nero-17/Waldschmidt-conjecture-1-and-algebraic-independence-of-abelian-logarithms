import Q484.MixedFull.ProductJet
import Q484.CrystalFull.JetTransportMarked
namespace Q484.CrystalFull
open Q484.Mixed Q484.Smooth Q484.Arch MvPowerSeries Matrix
variable {K Y : Type} [NormedField K] [DecidableEq Y] {n J : ℕ}

theorem jetDiff_degree (i j : JetIndex n J) :
    (Finsupp.equivFunOnFinite.symm (i.val-j.val)).degree < J := by
  rw [Finsupp.degree_apply]
  refine lt_of_le_of_lt (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) (fun _ _ _ => Nat.zero_le _)) ?_
  exact lt_of_le_of_lt (Finset.sum_le_sum fun k _ => Nat.sub_le (i.val k) (j.val k)) i.property

set_option backward.isDefEq.respectTransparency false in
theorem productJet_transport_coeff (S T : Y → MvPowerSeries (Fin n) K) {δ : ℝ}
    (hd : 0 ≤ δ) (h : ∀ y (m : Fin n →₀ ℕ), m.degree < J →
      ‖coeff m (S y) - coeff m (T y)‖ ≤ δ) (i j : JetIndex n J × Y) :
    ‖productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (S y)) i j -
     productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (T y)) i j‖ ≤ δ := by
  simp only [productJet, shiftedJet, Matrix.of_apply, globalJetOrder, Equiv.coe_fn_mk]
  split
  · exact h j.2 _ (jetDiff_degree i.1 j.1)
  · simpa using hd

variable {ι F : Type} [Field F] [CharZero F] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [Fintype ι]
set_option maxHeartbeats 2400000

theorem jetTransport_product (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0) (r : JetBaseData (Fin n) F K φ Δ)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    (base : ∀ i, JetSeriesBound ρ A (r.w i)) (c : JetSeriesBound ρ A r.c) :
    ∃ E : ℕ, ∀ (Ω G : Type) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (z : Y → ι × Fin 3 → PowerSeries K)
    (u : F) (_hu : ‖φ u‖ < ρ) (J H : ℕ) (f : MvPolynomial (ι × Fin 3) F)
    (T S : Y → ι × Fin 3 → MvPowerSeries (Fin n) K)
    (a : Y → ι → JetFrameData (Fin n) K (φ u))
    (_q : ∀ y i, JetMarkedSection K Ω G (z y (i,0)) (z y (i,1)) (z y (i,2))
      (a y i).c.val r.B r.α r.β)
    (_hc : ∀ y i, (a y i).c.val = r.c)
    (_hl : ∀ y i, (a y i).L.map PowerSeries.derivative = !![r.α,r.β;-r.k,-r.α] * (a y i).L)
    (_zero : ∀ y ij, JetSeriesBound ρ A (z y ij))
    (_dirs : ∀ y i j k, JetSeriesBound ρ A
      (jetMovingColumn (a y i).L ((a y i).B *ᵥ (a y i).ξ j) k))
    (_ht : ∀ y i, jetInvariantAt (fun j => T y (i,j)) (PowerSeries.constantCoeff (a y i).c.val)
      (fun j => (a y i).B *ᵥ (a y i).ξ j))
    (_hs : ∀ y i, jetInvariantAt (fun j => S y (i,j)) (jetAt (φ u) (a y i).c) (a y i).ξ)
    (_t : ∀ y i, PowerSeries.constantCoeff (z y i) = constantCoeff (T y i))
    (_s : ∀ y i, (∑' k, PowerSeries.coeff k (z y i) * (φ u)^k) = constantCoeff (S y i))
    (i j : JetIndex n J × Y),
    let source := fun y => MvPolynomial.aeval (S y) (MvPolynomial.map φ f)
    let target := fun y => MvPolynomial.aeval (T y) (MvPolynomial.map φ (centralTransport Δ r.field
        (MvPolynomial.rename Sum.inl f) u H))
    ‖productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (source y)) i j -
     productJet J (fun y m => coeff (Finsupp.equivFunOnFinite.symm m) (target y)) i j‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨E,hE⟩ := jetTransport_allMarked (ι := ι) φ hr Δ hΔ r ha hp base c
  refine ⟨E,?_⟩
  intro Ω G _ _ _ _ z u hu J H f T S a q hc hl zero dirs ht hs t s i j source target
  have bnd := fun y d hd => hE Ω G (z y) u hu J H d hd f (T y) (S y) (a y)
    (q y) (hc y) (hl y) (zero y) (dirs y) (ht y) (hs y) (t y) (s y)
  exact productJet_transport_coeff source target
    ((norm_nonneg _).trans (bnd j.2 _ (jetDiff_degree i.1 j.1))) bnd i j

#print axioms jetTransport_product
end Q484.CrystalFull

