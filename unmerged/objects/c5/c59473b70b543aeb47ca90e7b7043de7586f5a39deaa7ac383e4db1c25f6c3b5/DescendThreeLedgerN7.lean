import Q484.CrystalFull.DescendThreeTowerN7
import Q484.CrystalFull.DescendThreeRowsN7
import Q484.CrystalFull.DescendThreeChargeN7
import Q484.CrystalFull.DescendThreeChargeN7
namespace Q484.ChartPhysical
open Q484.Mixed Q484.FourierCut Q484.MixedSlots Q484.JointCrystal WeierstrassCurve.Affine
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 2400000 in
theorem descendThreeLedgerN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        let curves := fun i => (V i).toAffine
        ∀     (good : A → Prop) (T : ∀ y : A, ∀ i, Point ((curves i).baseChange Ω))
    (ht : ∀ y, good y → ∀ i, N • T y i = 0)
    (nt : ∀ y, good y → ∀ i, T y i ≠ 0)
    {d₀ : ℕ} (t : Multiplicative (Fin d₀ → ZMod N) ≃ A)
    (regular : (Fin d₀ → Fin N) → Prop)
    (preserve : ∀ γ : K ≃ₐ[F] K, ∀ y, good y ↔
      regular (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd))
    (coords : (Fin d₀ → Fin N) → ι × Fin 3 → ℂ)
    (pp : ι → PeriodPair)
    (model : ∀ (φ : K →+* ℂ) (γ : K ≃ₐ[F] K),
      (∀ seen, algebraMap Ω ℂ (algebraMap K Ω (γ seen)) = φ seen) →
      ∀ y, good y → ∀ i,
      let W := ((curves i).baseChange Ω).baseChange ℂ
      ∃ (g : Ω ≃ₐ[F] Ω) (z : Point ((curves i).baseChange Ω) → ℂ)
        (η : (pp i).lattice.toAddSubgroup →+ ℂ) (v : (pp i).lattice.toAddSubgroup),
      (∀ seen, algebraMap Ω ℂ (g (algebraMap K Ω seen)) = φ seen) ∧
      (∀ u ∉ (pp i).lattice, ∀ v : (pp i).lattice.toAddSubgroup,
        tracePeriodZeta (pp i) (u+v.val) = tracePeriodZeta (pp i) u + η v) ∧
      (∀ P Q, z P + z Q - z (P+Q) ∈ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → z P ∉ (pp i).lattice) ∧
      (∀ P, P ≠ 0 → ℘[pp i] (z P) = affineCoords W.toAffine (threeGridTorsionMap (curves i) g P) false + W.b₂/12 ∧
        ℘'[pp i] (z P) = 2*affineCoords W.toAffine (threeGridTorsionMap (curves i) g P) true +
          W.a₁*affineCoords W.toAffine (threeGridTorsionMap (curves i) g P) false + W.a₃) ∧
      v.val = N • z (T y i) ∧
      ∀ j, coords (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) (i,j) = ![η v / N - tracePeriodZeta (pp i) (z (T y i)),
        ℘[pp i] (z (T y i)), ℘'[pp i] (z (T y i))] j)
    [Algebra F ℂ] (embed : K →ₐ[F] ℂ)
    (hσ : ∀ a, embed a = algebraMap Ω ℂ (algebraMap K Ω a))
    (values : A → ι × Fin 3 → K) (seen : (Fin d₀ → Fin N) → ι × Fin 3 → ℂ)
    (hc : ∀ x, regular x → seen x = coords x)
    (read : ∀ φ : K →ₐ[F] ℂ, ∀ γ : K ≃ₐ[F] K, (∀ z, embed (γ z) = φ z) →
        ∀ y i, φ (values y i) = seen (residuePoint (t.symm (threeGridAction t (U γ) y)).toAdd) i)
    (sec : ∀ i, ∀ u ∉ (pp i).lattice, ∀ w ∉ (pp i).lattice, ℘[pp i] u ≠ ℘[pp i] w →
      ℘[pp i] (u+w) = ((℘'[pp i] u-℘'[pp i] w)/(2*(℘[pp i] u-℘[pp i] w)))^2 - ℘[pp i] u - ℘[pp i] w),
        let M := 2*(C₀*N)^3
        let Q := fun s => jetManyTransport c (fun t => (P t).map (algebraMap F K)) (fun t => (W t).map (algebraMap F K)) (f s) (algebraMap F K u) H
        let charges := fun s y => eval (values y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u y, good y → IdealClears den (charges u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, good y → ‖v.embedding (charges u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M := by

  obtain ⟨C₀,hC,d,r,k,R,hd,hr,hR,flow⟩ := descendThreeTowerN7 V input hw c P W u
  refine ⟨C₀,hC,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ _ f hf hi L hL hm _ N _ E Ω _ _ _ _ _ _ _ _ d₀ betti slot U hU
  intro curves good T ht nt t regular preserve coords pp model _ embed he values seen hc read sec
  obtain ⟨B,law,run⟩ := hall (A:=A) f hf hi L hL hm N betti slot U hU

  obtain ⟨a,ha⟩ := threeGridDescentN6 betti slot U hU
  obtain ⟨T',ht',_,_,_,eq⟩ := descendThreeRowsN7 curves a ha good T ht nt t U regular
    preserve coords pp model embed he values seen hc read sec B law betti
  exact descendThreeChargeN7 good _ values _ _ _ _ (fun y hy => funext (eq y hy)) (run T' ht')
#print axioms descendThreeLedgerN7
end Q484.ChartPhysical
