import Q484.CrystalFull.DescendThreeGlobalN7
import Q484.CrystalFull.DescendThreePeriodsN7
import Q484.CrystalFull.DescendThreeBaseIntegralN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.Height Q484.Crystal
open scoped NumberField PeriodPair Classical
set_option maxHeartbeats 2400000 in
theorem descendThreeFixedN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ {k₀ : Type} [Field k₀] [DecidableEq k₀] [DecidableEq K] (z : A → ι × Fin 3 → K) (N : ℕ), 0 < N →
    ∀ (curve : ι → WeierstrassCurve k₀),
    let E := fun i => (V i).baseChange K
    ∀
      (e : ∀ i, killedBy N (E i).toAffine.Point ≃+ killedBy N (curve i).toAffine.Point)
      (beta : ∀ i, (curve i).toAffine.Point → K),
    (∀ i, JetModelSlopeLaw (curve i) (E i) (e i) (beta i)) →
    (∀ i, Nat.card {P : (curve i).toAffine.Point // N • P = 0} = N^2) →
    (∀ y i, (∀ r, z y (i,r) = 0) ∨ ∃ T : (curve i).toAffine.Point, N • T = 0 ∧ T ≠ 0 ∧
      let x := affineCoords (E i).toAffine (jetLabelPoint (e i) T) false
      let a := affineCoords (E i).toAffine (jetLabelPoint (e i) T) true
      ∀ r, z y (i,r) = ![beta i T,x+(E i).b₂/12,2*a+(E i).a₁*x+(E i).a₃] r) →
        let M := 2*(C₀*N)^3
        let Q := fun s => jetManyTransport c (fun t => (P t).map (algebraMap F K)) (fun t => (W t).map (algebraMap F K)) (f s) (algebraMap F K u) H
        let values := fun s y => eval (z y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M := by
  obtain ⟨periods,per⟩ := descendThreePeriodsN7 V input
  obtain ⟨C₀,hC,d,r,k,R,hd,hr,hR,flow⟩ := descendThreeGlobalN7 periods c P W u
  refine ⟨C₀,hC,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := flow D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ _ f hf hi L hL hm k₀ _ _ _ z N hN curve E e beta law card labels
  exact hall (algebraMap F K) f hf hi L hL hm z N hN curve E e beta law card
    (per K) labels (descendThreeBaseIntegralN7 V hw K)
#print axioms descendThreeFixedN7
end Q484.ChartPhysical
