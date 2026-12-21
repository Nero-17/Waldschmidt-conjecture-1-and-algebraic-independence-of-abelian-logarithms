import Q484.CrystalFull.JetEmbedded

namespace Q484.CrystalFull
open MvPowerSeries
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetSpecialize_map (φ : F →+* K) (w : F)
    (P : MvPolynomial (HorizontalCoordinates ι) F) :
    MvPolynomial.map φ (jetSpecialize w P) =
      jetSpecialize (φ w) (MvPolynomial.map φ P) := by
  induction P using MvPolynomial.induction_on with
  | C a => simp [jetSpecialize]
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p i hp =>
    simp only [map_mul,hp]
    rcases i with i | b
    · simp [jetSpecialize,jetSpecializeVars]
    cases b <;> simp [jetSpecialize,jetSpecializeVars]

theorem jetEmbedded_coeff (φ : F →+* K) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (P : MvPolynomial (HorizontalCoordinates ι) F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    (u : F) (H : ℕ) (d : Option σ →₀ ℕ) (hd : d none = 0) :
    coeff d (MvPolynomial.aeval (g ∘ Sum.inl)
      (MvPolynomial.map φ (centralTransport Δ D P u H))) =
    finiteJet (MvPolynomial.map φ P) g d (φ u) H := by
  have he : (Δ.map φ).eval 0 = φ (Δ.eval 0) := by
    simpa using (Polynomial.eval_map_apply φ Δ (0:F))
  rw [← jetEval_transport φ g D flow P d hd,jetEval_map,centralTransport,
    jetSpecialize_map,map_inv₀,← he,jetSpecialize_aeval]
  symm
  refine jetCentralEval _ _ ?_ _ d hd
  intro i m hm
  rcases i with i | b
  · rfl
  cases b
  · rw [hX,jetCentralX m hm]
    exact (map_zero _).symm
  · rw [hw]
    exact jetCentralInv _ (by rw [he]; exact (map_ne_zero φ).mpr hΔ) m hm

theorem jetEmbedded_precision (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (P : MvPolynomial (HorizontalCoordinates ι) F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {B L c precision : ℝ} (hl : 0 ≤ L) (hc : 0 < c)
    (hp : ∀ i, ‖φ (P.coeff i)‖ ≤ (2:ℝ)^B)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) ((2:ℝ)^L))
    (hδ : δ⁻¹ ≤ (2:ℝ)^L) (u : F) (hu : ‖φ u‖ < ρ) (hu' : ‖φ u‖ / ρ ≤ (2:ℝ)^(-c))
    (degree J H : ℕ) (hdeg : P.totalDegree ≤ degree)
    (order : ⌈(B + L*((degree:ℝ)+J) + 40*precision)/c⌉₊ ≤ H)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂ C (jetEndpoint (φ u) ∘ g) (MvPolynomial.map φ P)) -
      coeff (d.mapDomain some) (MvPolynomial.aeval (g ∘ Sum.inl)
        (MvPolynomial.map φ (centralTransport Δ D P u H)))‖ ≤ (2:ℝ)^(-40*precision) := by
  have h : (d.mapDomain some) none = 0 := by
    have e := congrArg (fun q : Option σ →₀ ℕ => q none) (jetSlice_index d 0)
    simpa using e.symm
  have hm : (MvPolynomial.map φ P).totalDegree ≤ degree := by
    apply le_trans _ hdeg
    unfold MvPolynomial.totalDegree
    apply Finset.sup_mono
    intro m hm
    rw [MvPolynomial.mem_support_iff,MvPolynomial.coeff_map] at hm
    exact MvPolynomial.mem_support_iff.mpr fun he => hm (by rw [he,map_zero])
  rw [jetEmbedded_coeff φ Δ hΔ D P g hX hw flow u H _ h,
    ← jetEndpoint_eval hr hd (φ u) hu g (MvPolynomial.map φ P)
    (Real.one_le_rpow (by norm_num : (1:ℝ) ≤ 2) hl)
    (fun i => by rw [MvPolynomial.coeff_map]; exact hp i) hg]
  exact transportJetPrecision hr hd hd' (MvPolynomial.map φ P) g
    hl hc (fun m => by rw [MvPolynomial.coeff_map]; exact hp _) hg hδ (φ u) hu hu'
    degree J H hm order _ h hj

end Q484.CrystalFull
