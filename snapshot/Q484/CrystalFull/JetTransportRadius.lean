import Q484.CrystalFull.JetTransportUniform

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

variable [Fintype σ]

theorem jetTransport_radius (φ : F →+* K) {ρ : ℝ} (hr : 0 < ρ)
    (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p) :
    ∃ E : ℕ, ∀ (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
    (base : ∀ i, ∃ w : PowerSeries K, g (.inr i) = jetULift w ∧ JetSeriesBound ρ A w)
    (zero : ∀ ij, JetSeriesBound ρ A (jetZeroRestriction (g (.inl ij))))
    (c : ∀ i, JetSeriesBound ρ A (a i).c.val)
    (dirs : ∀ i j k, JetSeriesBound ρ A
      (jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) k))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (g (.inl i))) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (g (.inl i))) * (φ u)^n) =
      constantCoeff (S i)),
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (centralTransport Δ D
        (MvPolynomial.rename Sum.inl f) u H)))‖ ≤
      jetGaussNorm φ f * p^(E*(f.totalDegree+J+1)) * (‖φ u‖ / ρ)^(H+1) := by
  obtain ⟨δ,hd,hd',bound⟩ := jetInvariant_radius (σ := σ) (K := K) hr ha
  obtain ⟨E,hE⟩ := jetTransport_uniform (σ := σ) φ hr hd hd' Δ hΔ D ha hp
  refine ⟨E,?_⟩
  intro g hX hw flow u hu J H d hj f T S a along base zero c dirs ht hs t s
  refine hE g hX hw flow ?_ u hu J H d hj f T S a along ht hs t s
  rintro (⟨i,k⟩ | i)
  · obtain ⟨hx,hy,hb⟩ := bound (g (.inl (i,0))) (g (.inl (i,1))) (g (.inl (i,2)))
      (a i).c.val (fun j => jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) 0)
      (fun j => jetMovingColumn (a i).L ((a i).B *ᵥ (a i).ξ j) 1)
      (zero (i,0)) (zero (i,1)) (zero (i,2)) (c i)
      (fun j => dirs i j 0) (fun j => dirs i j 1)
      (along i).1 (along i).2.1 (along i).2.2
    fin_cases k
    · exact hx
    · exact hy
    · exact hb
  · obtain ⟨w,he,hw'⟩ := base i
    rw [he]
    exact jetULift_bound hr hd w hw'

end Q484.CrystalFull
