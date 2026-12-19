import Q484.CrystalFull.JetBaseData

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K Ω G : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
  [IsUltrametricDist K] [CompleteSpace K] [Fintype σ] [Fintype ι] [Field Ω] [CharZero Ω]
  [Algebra K Ω] [AddCommGroup G]

theorem jetTransport_allMarked (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (r : JetBaseData σ F K φ Δ)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    (base : ∀ i, JetSeriesBound ρ A (r.w i)) (c : JetSeriesBound ρ A r.c) :
    ∃ E : ℕ, ∀ (Ω G : Type*) [Field Ω] [CharZero Ω] [Algebra K Ω] [AddCommGroup G]
    (z : ι × Fin 3 → PowerSeries K)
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
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (centralTransport Δ r.field
        (MvPolynomial.rename Sum.inl f) u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨E,hE⟩ := jetTransport_radius (σ := σ) (ι := ι) φ hr Δ hΔ r.field ha hp
  refine ⟨E,?_⟩
  intro Ω G _ _ _ _ z u hu J H d hj f T S a q hc hl zero dirs ht hs t s
  obtain ⟨g,hg,restrict,along,flow⟩ := r.jets a z q hc hl
  refine hE g (by rw [hg,r.x,jetULift_X]) (by rw [hg]; exact r.inv) flow
    u hu J H d hj f T S a along (fun i => ⟨r.w i,hg i,base i⟩) ?_ ?_ dirs ht hs ?_ ?_
  · intro i
    rw [restrict]
    exact zero i
  · intro i
    rw [hc]
    exact c
  · intro i
    rw [restrict]
    exact t i
  · intro i
    simp only [restrict]
    exact s i

theorem jetTransport_marked (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (r : JetBaseData σ F K φ Δ)
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p)
    (base : ∀ i, JetSeriesBound ρ A (r.w i)) (c : JetSeriesBound ρ A r.c) :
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
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (centralTransport Δ r.field
        (MvPolynomial.rename Sum.inl f) u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨E,hE⟩ := jetTransport_allMarked (ι := ι) φ hr Δ hΔ r ha hp base c
  exact ⟨E,hE Ω G⟩

end Q484.CrystalFull
