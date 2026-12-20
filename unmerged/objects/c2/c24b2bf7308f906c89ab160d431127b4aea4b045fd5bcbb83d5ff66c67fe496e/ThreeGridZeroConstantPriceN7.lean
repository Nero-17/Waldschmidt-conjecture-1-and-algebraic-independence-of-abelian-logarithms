import Q484.MixedSlots.ThreeGridZeroWholePriceN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open IsDedekindDomain
open scoped NumberField
open Q484.Height Q484.Crystal Q484.Signed.Direct
open scoped PeriodPair
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000 in
theorem threeGridZeroConstantPriceN7 [DecidableEq ℂ] (periods : Finset PeriodPair) {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ bound : ℝ, 1 ≤ bound ∧ ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] (j : F →+* K)
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ {κ : Type} [Field κ] [DecidableEq κ] [DecidableEq K] (N : ℕ), 0 < N →
    ∀ (D₀ : ι → WeierstrassCurve κ) (E₀ : ι → WeierstrassCurve K)
      (e₀ : ∀ i, killedBy N (E₀ i).toAffine.Point ≃+ killedBy N (D₀ i).toAffine.Point)
      (β₀ : ∀ i, (D₀ i).toAffine.Point → K)
      (z : A → ι × Fin 3 → K),
    (∀ i, JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) (β₀ i)) →
    (∀ i, Nat.card {P : (D₀ i).toAffine.Point // N • P = 0} = N^2) →
    (∀ i (j : K →+* ℂ), ∃ L ∈ periods, ∃ π : ℂ →+ ((E₀ i).map j).toAffine.Point,
      (∀ u, π u = 0 ↔ u ∈ L.lattice) ∧
      (∀ u ∉ L.lattice,
        ℘[L] u = affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).b₂/12 ∧
        ℘'[L] u = 2*affineCoords ((E₀ i).map j).toAffine (π u) true +
          ((E₀ i).map j).a₁*affineCoords ((E₀ i).map j).toAffine (π u) false + ((E₀ i).map j).a₃) ∧
      Function.Surjective π) →
    (∀ y i, (∀ r, z y (i,r) = 0) ∨ ∃ T : (D₀ i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) false
      let a := affineCoords (E₀ i).toAffine (jetLabelPoint (e₀ i) T) true
      ∀ r, z y (i,r) = ![x+(E₀ i).b₂/12,2*a+(E₀ i).a₁*x+(E₀ i).a₃,β₀ i T] r) →
    (∀ i, IsIntegral ℤ (E₀ i).a₁ ∧ IsIntegral ℤ (E₀ i).a₂ ∧ IsIntegral ℤ (E₀ i).a₃ ∧
      IsIntegral ℤ (E₀ i).a₄ ∧ IsIntegral ℤ (E₀ i).a₆) →
    let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
    let values := fun s y => eval (z y) (Q s)
    let B := Real.exp (L+cost)
    let deg := D+2*H
    let M := 2*(bound*N)^3
    (∀ y, (∀ a, z y a = 0) → ∀ s, values s y = eval (fun _ => (0 : K)) (Q s)) ∧
    (∀ (φ : K →+* ℂ) s, ‖φ (eval (fun _ => (0 : K)) (Q s))‖ ≤ B*M^deg) ∧
    (∀ (φ : K →+* ℂ) s y, ‖φ (values s y)‖ ≤ B*M^deg) ∧
    jointEnvelope (fun x => ∃ y s, values s y = x)
      (Real.log ((n*(12*N^4)^deg : ℕ):ℝ) + Real.log (max 1 (B*M^deg))) := by
  obtain ⟨bound,hbound,d,r,k,R,hd,hr,hR,flow⟩ := threeGridZeroWholePriceN7 periods c P W u
  refine ⟨bound,hbound,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm κ _ _ _ N hN D₀ E₀ e₀ β₀ z law card uniform labels integral Q values B deg M
  have whole := hall (A:=A) j f hf hi L hL hm N hN D₀ E₀ e₀ β₀ z law card uniform labels integral
  have origin := hall (A:=Unit) j f hf hi L hL hm N hN D₀ E₀ e₀ β₀
    (fun _ _ => 0) law card uniform (fun _ _ => Or.inl (fun _ => rfl)) integral
  refine ⟨?_,fun φ s => origin.1 φ s (),whole⟩
  intro y hy s
  exact congrArg (fun v => eval v (Q s)) (funext hy)

#print axioms threeGridZeroConstantPriceN7
end Q484.ChartPhysical
