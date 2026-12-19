import Q484.CrystalFull.JetFrameNorm

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetTransport_uniform (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    {A p : ℝ} (ha : 1 ≤ A) (hp : 1 < p) :
    ∃ E : ℕ, ∀ (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (_hj : d.degree < J) (f : MvPolynomial (ι × Fin 3) F)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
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
  obtain ⟨E,hE⟩ := jetTransport_constant ha hd hp
  refine ⟨E,?_⟩
  intro g hX hw flow hg u hu J H d hj f T S a along ht hs t s
  have hj' : (d.mapDomain some).degree ≤ J := by rw [jetOrder_some]; exact hj.le
  refine (jetTransport_frame φ hr hd hd' Δ hΔ D f g hX hw flow ha (jetGaussNorm_coeff φ f)
    hg u hu J H d hj' T S a along ht hs t s).trans ?_
  rw [mul_div_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hE _ _)
    ((norm_nonneg _).trans (jetGaussNorm_coeff φ f 0))) (by positivity)

end Q484.CrystalFull
