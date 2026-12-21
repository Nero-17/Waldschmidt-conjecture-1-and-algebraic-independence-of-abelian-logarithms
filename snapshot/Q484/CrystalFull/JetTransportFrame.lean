import Q484.CrystalFull.JetFrameData

namespace Q484.CrystalFull
open MvPowerSeries Matrix
variable {σ ι F K : Type*} [Field F] [CharZero F] [NormedField K] [CharZero K]
    [IsUltrametricDist K] [CompleteSpace K]

theorem jetTransport_frame (φ : F →+* K) {ρ δ : ℝ} (hr : 0 < ρ)
    (hd : 0 < δ) (hd' : δ ≤ 1) (Δ : Polynomial F) (hΔ : Δ.eval 0 ≠ 0)
    (D : Derivation F (MvPolynomial (HorizontalCoordinates ι) F)
      (MvPolynomial (HorizontalCoordinates ι) F))
    (f : MvPolynomial (ι × Fin 3) F)
    (g : HorizontalCoordinates ι → MvPowerSeries (Option σ) K)
    (hX : g (.inr false) = X none)
    (hw : g (.inr true) = (Polynomial.aeval (X none : MvPowerSeries (Option σ) K) (Δ.map φ))⁻¹)
    (flow : ∀ i, pderiv none (g i) = jetEval φ g (D (MvPolynomial.X i)))
    {M A : ℝ} (ha : 1 ≤ A) (hp : ∀ i, ‖φ (f.coeff i)‖ ≤ M)
    (hg : ∀ i, (mixedJetRadius ρ δ hr hd).Bound (g i) A)
    (u : F) (hu : ‖φ u‖ < ρ) (J H : ℕ)
    (d : σ →₀ ℕ) (hj : (d.mapDomain some).degree ≤ J)
    (T S : ι × Fin 3 → MvPowerSeries σ K)
    (a : ι → JetFrameData σ K (φ u))
    (along : ∀ i, jetFrameAlong (a i) (fun j => g (.inl (i,j))))
    (ht : ∀ i, jetInvariantAt (fun j => T (i,j)) (PowerSeries.constantCoeff (a i).c.val)
      (fun j => (a i).B *ᵥ (a i).ξ j))
    (hs : ∀ i, jetInvariantAt (fun j => S (i,j)) (jetAt (φ u) (a i).c) (a i).ξ)
    (t : ∀ i, PowerSeries.constantCoeff (jetZeroRestriction (g (.inl i))) = constantCoeff (T i))
    (s : ∀ i, (∑' n, PowerSeries.coeff n (jetZeroRestriction (g (.inl i))) * (φ u)^n) =
      constantCoeff (S i)) :
    ‖coeff d (MvPolynomial.aeval S (MvPolynomial.map φ f)) -
      coeff d (MvPolynomial.aeval T (MvPolynomial.map φ (centralTransport Δ D
        (MvPolynomial.rename Sum.inl f) u H)))‖ ≤
      M * A^f.totalDegree / δ^J * (‖φ u‖ / ρ)^(H+1) := by
  have values (i : ι) := jetFrameData_values hr hd hu (a i) (fun j => g (.inl (i,j)))
    (fun j => T (i,j)) (fun j => S (i,j)) (fun j => hg (.inl (i,j))) (along i)
    (ht i) (hs i) (fun j => t (i,j)) (fun j => s (i,j))
  have hm := (norm_nonneg _).trans (hp 0)
  have hcoeff : ∀ i, ‖φ ((MvPolynomial.rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι)
      f).coeff i)‖ ≤ M := by
    intro i
    by_cases h : (MvPolynomial.rename (Sum.inl : ι × Fin 3 → HorizontalCoordinates ι)
      f).coeff i = 0
    · rw [h,map_zero,norm_zero]
      exact hm
    obtain ⟨b,rfl,_⟩ := MvPolynomial.coeff_rename_ne_zero _ _ _ h
    rw [MvPolynomial.coeff_rename_mapDomain _ Sum.inl_injective]
    exact hp b
  refine (jetTransport_tail φ hr hd hd' Δ hΔ D f _ rfl g hX hw flow ha hcoeff hg u hu
    J H d hj T S (fun i => (values i.1).1 i.2) (fun i => (values i.1).2 i.2)).trans ?_
  exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_right₀ ha (MvPolynomial.totalDegree_rename_le _ _))
      hm) (by positivity)) (by positivity)

end Q484.CrystalFull
