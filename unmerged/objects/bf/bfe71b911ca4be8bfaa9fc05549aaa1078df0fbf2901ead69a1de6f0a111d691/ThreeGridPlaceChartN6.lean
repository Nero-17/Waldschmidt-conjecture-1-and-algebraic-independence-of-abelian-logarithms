import Q484.MixedSlots.ThreeGridPlaceRadiusN6
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth Q484.Arch Q484.Mixed MvPolynomial Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 3500000
variable {d N : ℕ} [NeZero N]
local notation "G" => Multiplicative (Fin d → ZMod N)
theorem threeGridPlaceChartN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)

    {A R I : Type} [NormedField A] [NormedAlgebra A L] [CommRing R] [Algebra A R]
    [Fintype I] (X : I → R)
    (gen : ∀ f : R, ∃ Q : MvPolynomial I A, MvPolynomial.aeval X Q = f)
    (D : R →+ R) (constants : ∀ z : A, D (algebraMap A R z) = 0)
    (leib : ∀ x y, D (x * y) = D x * y + x * D y)
    (σ₁ : G → R →+* K)
    (scalar : ∀ y z, σ (σ₁ y (algebraMap A R z)) = algebraMap A L z) :
    let w := fun i => 1 + ∑ y : G, ‖σ (σ₁ y (X i))‖
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (t₀ : K) (C r : ℝ) (ht : ‖σ t₀‖ < δ) (ratio : ‖σ t₀‖ / δ ≤ (2 : ℝ)^(-r))
    (hp : 0 ≤ scale) (hr : 0 < r) (budget : 41 ≤ r*C)
    (flowData : ∀ y ∉ bad, ∀ j, (∑ k, j k) ≤ J →
      ∃ (base : F →+* R) (coord : ι → R) (mark : V → R) (ev : L → R →+* L),
      let f := eval₂Hom (eval₂Hom base coord) mark (P j)
      ChartBound (K := A) X w f ((2 : ℝ)^scale) ∧
      (∀ z, ev (σ t₀) (base z) = ρ (u z)) ∧
      (∀ i, ev (σ t₀) (coord i) = σ (γ (values y i))) ∧
      (∀ v, ev (σ t₀) (mark v) = ρ (Γ v)) ∧
      (∀ x, HasFPowerSeriesOnBall (fun z => ev z x)
        (FormalMultilinearSeries.ofScalars L (fun n : ℕ =>
          σ (σ₁ y (D^[n] x)) * (n.factorial : L)⁻¹)) 0 (ENNReal.ofReal δ)) ∧
      a y j = threeGridTruncN6 (σ₁ y) D f t₀ ⌈C * scale⌉₊),
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by


  intro w
  have hw (i : I) : 0 < w i := by unfold w; positivity
  have hx (y : G) (i : I) : ‖σ (σ₁ y (X i))‖ ≤ w i := by
    unfold w
    exact (Finset.single_le_sum (f := fun z : G => ‖σ (σ₁ z (X i))‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ y)).trans (le_add_of_nonneg_left zero_le_one)
  obtain ⟨B,s,hB,hδ,step,upper,bounds⟩ :=
    threeGridPlaceRadiusN6 (K := K) X w hw gen D constants leib ultra
  refine ⟨_,hδ,?_⟩
  intro t₀ C r ht ratio hp hr budget data
  apply threeGridPlaceFlowGaussN6 J values P σ₀ U c read γ π hπ σ u ρ Γ compat a bad scale
    ultra t₀ _ C r ht ratio hp hr budget (R := R) B hB.le rfl
  intro y hy j hj
  obtain ⟨base,coord,mark,ev,hf,hb,hc,hm,flow,ha⟩ := data y hy j hj
  have hs (z : A) : ‖σ (σ₁ y (algebraMap A R z))‖ ≤ ‖z‖ := by
    rw [scalar,norm_algebraMap']
  exact ⟨base,coord,mark,σ₁ y,D,s,ev,upper _ _ hf,(bounds σ (σ₁ y) hs (hx y)).1,
    step,hb,hc,hm,flow,ha⟩
#print axioms threeGridPlaceChartN6
theorem threeGridPlaceUniformChartN6 {F K E V ι : Type} [Field F] [Field K] [Field E] [Algebra F K]
    (J : ℕ) [Algebra F ℂ]
    (values : G → ι → K) (P : (Fin d → ℕ) → MvPolynomial V (MvPolynomial ι F))
    (σ₀ : K →ₐ[F] ℂ) (U : (K ≃ₐ[F] K) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (c : (Fin d → Fin N) → ι → ℂ)
    (read : ∀ (φ : K →ₐ[F] ℂ) (g : K ≃ₐ[F] K), (∀ z, σ₀ (g z) = φ z) →
      ∀ y i, φ (values y i) = c (residuePoint ((U g).val.mulVec y.toAdd)) i)
    (γ : K ≃ₐ[F] K) (π : Equiv.Perm G)
    (hπ : ∀ y, (π y).toAdd = (U γ).val.mulVec y.toAdd) {L : Type} [NontriviallyNormedField L] [CompleteSpace L] [Fact (Nat.Prime 3)] [NormedAlgebra ℚ_[3] L] (σ : K →+* L)
    (u : F →+* E) (ρ : E →+* L) (Γ : V → E)
    (compat : ∀ a, ρ (u a) = σ (algebraMap F K a))
    (a : G → (Fin d → ℕ) → K) (bad : Finset G) (scale : ℝ)
    (ultra : ∀ a b : L, ‖a+b‖ ≤ max ‖a‖ ‖b‖)

    {A R I : Type} [NormedField A] [NormedAlgebra A L] [CommRing R] [Algebra A R]
    [Fintype I] (X : I → R)
    (gen : ∀ f : R, ∃ Q : MvPolynomial I A, MvPolynomial.aeval X Q = f)
    (D : R →+ R) (constants : ∀ z : A, D (algebraMap A R z) = 0)
    (leib : ∀ x y, D (x * y) = D x * y + x * D y)
    (σ₁ : G → R →+* K)
    (scalar : ∀ y ∉ bad, ∀ z, σ (σ₁ y (algebraMap A R z)) = algebraMap A L z)
    (w : I → ℝ) (hw : ∀ i, 0 < w i)
    (hx : ∀ y ∉ bad, ∀ i, ‖σ (σ₁ y (X i))‖ ≤ w i) :
    ∃ δ : ℝ, 0 < δ ∧
    ∀ (t₀ : K) (C r : ℝ) (ht : ‖σ t₀‖ < δ) (ratio : ‖σ t₀‖ / δ ≤ (2 : ℝ)^(-r))
    (hp : 0 ≤ scale) (hr : 0 < r) (budget : 41 ≤ r*C)
    (flowData : ∀ y ∉ bad, ∀ j, (∑ k, j k) ≤ J →
      ∃ (base : F →+* R) (coord : ι → R) (mark : V → R) (ev : L → R →+* L),
      let f := eval₂Hom (eval₂Hom base coord) mark (P j)
      ChartBound (K := A) X w f ((2 : ℝ)^scale) ∧
      (∀ z, ev (σ t₀) (base z) = ρ (u z)) ∧
      (∀ i, ev (σ t₀) (coord i) = σ (γ (values y i))) ∧
      (∀ v, ev (σ t₀) (mark v) = ρ (Γ v)) ∧
      (∀ x, HasFPowerSeriesOnBall (fun z => ev z x)
        (FormalMultilinearSeries.ofScalars L (fun n : ℕ =>
          σ (σ₁ y (D^[n] x)) * (n.factorial : L)⁻¹)) 0 (ENNReal.ofReal δ)) ∧
      a y j = threeGridTruncN6 (σ₁ y) D f t₀ ⌈C * scale⌉₊),
    let raw := productJet J (fun y j => MvPolynomial.map (eval₂Hom (algebraMap F K) (values y)) (P j))
    let sample := ((waveShear (productPerm d J π) raw).map (MvPolynomial.map σ)).map
      (eval (fun b => ρ (Γ b)))
    ∃ original : Matrix (JetIndex d J × G) (JetIndex d J × G) L,
      ((productJet J a).map σ - original).rank ≤ Fintype.card (JetIndex d J) * bad.card ∧
      ∀ i j, ‖(original - sample) i j‖ ≤ (2:ℝ)^(-40 * scale) := by


  obtain ⟨B,s,hB,hδ,step,upper,bounds⟩ :=
    threeGridPlaceRadiusN6 (K := K) X w hw gen D constants leib ultra
  refine ⟨_,hδ,?_⟩
  intro t₀ C r ht ratio hp hr budget data
  apply threeGridPlaceFlowGaussN6 J values P σ₀ U c read γ π hπ σ u ρ Γ compat a bad scale
    ultra t₀ _ C r ht ratio hp hr budget (R := R) B hB.le rfl
  intro y hy j hj
  obtain ⟨base,coord,mark,ev,hf,hb,hc,hm,flow,ha⟩ := data y hy j hj
  have hs (z : A) : ‖σ (σ₁ y (algebraMap A R z))‖ ≤ ‖z‖ := by
    rw [scalar y hy,norm_algebraMap']
  exact ⟨base,coord,mark,σ₁ y,D,s,ev,upper _ _ hf,(bounds σ (σ₁ y) hs (hx y hy)).1,
    step,hb,hc,hm,flow,ha⟩
#print axioms threeGridPlaceUniformChartN6
end Q484.ChartPhysical

