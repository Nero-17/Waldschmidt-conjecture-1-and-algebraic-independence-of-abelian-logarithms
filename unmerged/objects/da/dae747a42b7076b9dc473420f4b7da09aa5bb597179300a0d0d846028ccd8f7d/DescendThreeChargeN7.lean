import Q484.CrystalFull.DescendThreeTowerN7
import Q484.CrystalFull.DescendThreeBettiN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 2400000 in
theorem descendThreeChargeN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (V : ι → WeierstrassCurve F)
    (input : ∀ i (σ : F →+* ℂ), ∃ L, SignedPointPeriod ((V i).map σ) L)
    (hw : ∀ i, IsIntegral ℤ (V i).a₁ ∧ IsIntegral ℤ (V i).a₂ ∧ IsIntegral ℤ (V i).a₃ ∧
      IsIntegral ℤ (V i).a₄ ∧ IsIntegral ℤ (V i).a₆) (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ C₀ : ℝ, 1 ≤ C₀ ∧ ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] [Algebra F K]
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ [DecidableEq K] (N : ℕ) [NeZero N],
        let E := fun i => (V i).baseChange K
        ∀ {Ω : Type} [Field Ω] [Algebra F Ω] [Algebra K Ω] [IsScalarTower F K Ω]
          [DecidableEq Ω] [Algebra Ω ℂ] [Normal F K] [IsGalois K Ω] {d₀ : ℕ}
          (betti : ∀ i, Q484.JointCrystal.CurveBetti (V i).toAffine Ω) (slot : ι → Fin 2 ↪ Fin d₀)
          (U : (K ≃ₐ[F] K) →* (Matrix (Fin d₀) (Fin d₀) (ZMod N))ˣ),
          (∀ (g : Ω ≃ₐ[F] Ω) i, (U (g.restrictNormal K)).val.submatrix (slot i) (slot i) =
            (betti i).finiteMatrix N (NeZero.ne N) g) →
        ∃ beta : ∀ i, (E i).toAffine.Point → K,
        (∀ i, JetModelSlopeLaw (E i) (E i) (AddEquiv.refl (killedBy N (E i).toAffine.Point)) (beta i)) ∧
        ∀ (T : A → ∀ i, (E i).toAffine.Point), (∀ y i, N • T y i = 0) →
        let z := fun (y : A) (a : ι × Fin 3) =>
          if T y a.1 = 0 then (0:K) else
          let x := affineCoords (E a.1).toAffine (T y a.1) false
          let v := affineCoords (E a.1).toAffine (T y a.1) true
          ![beta a.1 (T y a.1),x+(E a.1).b₂/12,2*v+(E a.1).a₁*x+(E a.1).a₃] a.2
        let M := 2*(C₀*N)^3
        let Q := fun s => jetManyTransport c (fun t => (P t).map (algebraMap F K)) (fun t => (W t).map (algebraMap F K)) (f s) (algebraMap F K u) H
        ∀ (good : A → Prop) (actual : S → A → K), (∀ s y, good y → actual s y = eval (z y) (Q s)) →
        let values := fun s (y : Subtype good) => actual s y.val
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M := by
  obtain ⟨C₀,hC,d,r,k,R,hd,hr,hR,flow⟩ := descendThreeTowerN7 V input hw c P W u
  refine ⟨C₀,hC,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ _ f hf hi L hL hm _ N _ E Ω _ _ _ _ _ _ _ _ d₀ betti slot U hU
  obtain ⟨beta,hbeta,htower⟩ := hall (A:=A) f hf hi L hL hm N betti slot U hU
  refine ⟨beta,hbeta,?_⟩
  intro T ht z M Q good actual heq values B deg den radius
  obtain ⟨hne,hclear,hpos,hbound,hcost⟩ := htower T ht
  refine ⟨hne,?_,hpos,?_,hcost⟩
  · intro s y
    unfold values
    rw [heq s y.val y.property]
    exact hclear s y.val
  · intro v s y
    unfold values
    rw [heq s y.val y.property]
    exact hbound v s y.val
#print axioms descendThreeChargeN7
end Q484.ChartPhysical
