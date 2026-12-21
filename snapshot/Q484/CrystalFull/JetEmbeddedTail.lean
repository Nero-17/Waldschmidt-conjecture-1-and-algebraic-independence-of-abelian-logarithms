import Q484.CrystalFull.JetEmbeddedPrecision

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetEmbedded_tail (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (P : MvPolynomial (HorizontalCoordinates ι) F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂ C (jetEndpoint (φ u) ∘ g) (MvPolynomial.map φ P)) -
      coeff (d.mapDomain some) (MvPolynomial.aeval (g ∘ Sum.inl)
        (MvPolynomial.map φ (centralTransport Δ D P u H)))‖ ≤
      M * A^P.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have h : (d.mapDomain some) none = 0 := by
    have e := congrArg (fun q : Option σ →₀ ℕ => q none) (jetSlice_index d 0)
    simpa using e.symm
  have hmp : ∀ i, ‖(MvPolynomial.map φ P).coeff i‖ ≤ M :=
    fun i => by rw [MvPolynomial.coeff_map]; exact hp _
  have hm : (MvPolynomial.map φ P).totalDegree ≤ P.totalDegree := by
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hm
    exact MvPolynomial.mem_support_iff.mpr fun he => hm (by rw [he,map_zero])
  rw [jetEmbedded_coeff φ Δ hΔ D P g hX hw flow u H _ h,
    ← jetEndpoint_eval hr hd (φ u) hu g (MvPolynomial.map φ P) ha hmp hg]
  refine (jetPolynomialTail hr hd hd' (MvPolynomial.map φ P) g ha hmp hg
    (φ u) hu J H _ h hj).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha hm)
      ((norm_nonneg _).trans (hp 0))) (by positivity)) (by positivity)

end Q484.CrystalFull
