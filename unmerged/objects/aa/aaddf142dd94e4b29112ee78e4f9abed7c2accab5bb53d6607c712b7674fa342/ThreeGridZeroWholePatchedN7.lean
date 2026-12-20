import Q484.MixedSlots.ThreeGridZeroWholeLabelN7
import Q484.MixedSlots.ThreeGridZeroRawClearN7
namespace Q484.MixedSlots
open Q484.ChartPhysical Q484.Crystal Q484.CrystalFull Q484.Height Q484.Local Q484.Smooth
open Q484.Mixed Q484.Arch Q484.Division MvPolynomial
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 4200000
set_option maxRecDepth 7200
theorem threeGridZeroWholePatchedN7 [DecidableEq ℂ] (periods : Finset PeriodPair)
    {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∃ r : ℕ, ∃ R : ℝ, 0 < r ∧ 0 ≤ R ∧
    ∀ (D b : ℕ), 0 < b →
    let n := r^D*b
    let cost := R*(D:ℝ)
    0 < n ∧ Real.log n ≤ Real.log b + cost ∧
    ∀ {K A L Ω V : Type} [Field K] [NumberField K] [Field L] [Algebra L K]
      [DecidableEq A] [Fintype V] (j : F →+* K) {d : ℕ}
      (J : ℕ) (r₁ r₂ : ι → Fin d → MvPolynomial V L) (g₂ : ι → L)
      (q : Ω → MvPolynomial (V ⊕ (ι × Fin 3)) L),
    let f := threeGridZeroRawF (K:=K) J r₁ r₂ g₂ q
    (∀ s, (f s).totalDegree ≤ D) →
    (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
    ∀ (mass : ℝ), 0 ≤ mass →
    (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ mass) →
        ∀ {κ : Type} [Field κ] [DecidableEq κ] [DecidableEq K] (N : ℕ), 0 < N →
    ∀ (D₀ : ι → WeierstrassCurve κ) (E₀ : ι → WeierstrassCurve K)
      (e₀ : ∀ i, killedBy N (E₀ i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point),

    (∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : K →+* ℂ), ∃ L ∈ periods, ∃ π : ℂ →+ ((E₀ i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E₀ i).map j).toAffine (π u) true +
          ((E₀ i).map j).a₁*affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ i, IsIntegral ℤ (E₀ i).a₁ ∧ IsIntegral ℤ (E₀ i).a₂ ∧ IsIntegral ℤ (E₀ i).a₃ ∧
      IsIntegral ℤ (E₀ i).a₄ ∧ IsIntegral ℤ (E₀ i).a₆) →
    ∃ β₀ : ∀ i, (D₀ i).toAffine.Point → K,
    (∀ i, JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) (β₀ i)) ∧
    ∀ (points : A → ∀ i, (D₀ i).toAffine.Point), (∀ y i, N • points y i = 0) →
    let z := fun (y : A) (a : ι × Fin 3) =>
          if points y a.1 = 0 then (0 : K) else
          let p := jetLabelPoint (e₀ a.1) (points y a.1)
          let x := affineCoords (E₀ a.1).toAffine p false
          let v := affineCoords (E₀ a.1).toAffine p true
          ![x + (E₀ a.1).b₂/12, 2*v + (E₀ a.1).a₁*x + (E₀ a.1).a₃,
            β₀ a.1 (points y a.1)] a.2
    let values := fun y (i : ι × Fin 3) => z y (i.1, (![2,0,1] : Fin 3 → Fin 3) i.2)
    let raw := fun t => productJet J (fun y a =>
      MvPolynomial.map (eval₂Hom (algebraMap L K) (values y))
        (threeGridTaylor (threeGridManyFieldN6 r₁ r₂ g₂) (q t) a))
    let den : ℕ := n*(12*N^4)^D
    let arch := Real.exp (mass + cost)*(2*(bound*N)^3)^D
    0 < den ∧
    (∀ t i j m, IdealClears (Ideal.span {(den : 𝓞 K)}) ((raw t i j).coeff m)) ∧
    ∀ limit : ℝ, arch ≤ (2:ℝ)^limit →
    jointEnvelope (fun x => ∃ t i j m, (raw t i j).coeff m = x)
      (Real.log den + Real.log (max 1 arch)) ∧
    ∀ t (φ : K →+* ℂ) i j m, ‖φ ((raw t i j).coeff m)‖ ≤ (2:ℝ)^limit := by
  obtain ⟨bound,hbound,d₀,r,k,R,hd,hr,hR,flow⟩ := threeGridZeroWholeLabelN7 periods c P W u
  refine ⟨bound,hbound,r,R,hr,hR,?_⟩
  intro D b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D 0 b hb
  simp only [zero_mul, mul_zero, add_zero, Nat.factorial_zero, pow_zero, one_mul,
    Nat.cast_zero, zero_add] at hn hlog hall
  refine ⟨hn,hlog,?_⟩
  intro K A L Ω V _ _ _ _ _ _ j d J r₁ r₂ g₂ q f hf hi mass hmass hm
    κ _ _ _ N hN D₀ E₀ e₀ card uniform integral
  obtain ⟨β₀,law,all⟩ := hall (A:=A) j f hf hi mass hmass hm N hN D₀ E₀ e₀ card uniform integral
  refine ⟨β₀,law,?_⟩
  intro points ht z values raw den arch
  obtain ⟨clear,absBound,joint⟩ := all points ht
  have rawClear := threeGridZeroRawClearN7 J r₁ r₂ g₂ q c (fun t => (P t).map j)
    (fun t => (W t).map j) (j u) z den (Real.log den + Real.log (max 1 arch)) clear joint
  refine ⟨by unfold den n; positivity, rawClear.1, ?_⟩
  intro limit hlimit
  exact threeGridZeroRawTransferN7 J r₁ r₂ g₂ q c (fun t => (P t).map j)
    (fun t => (W t).map j) (j u) z (Real.log den + Real.log (max 1 arch)) limit joint
    (fun φ s y => (absBound φ s y).trans hlimit)
#print axioms threeGridZeroWholePatchedN7
end Q484.MixedSlots
