import Q484.MixedSlots.ThreeGridZeroModelPriceN7
import Q484.CrystalFull.JetModelSlopePeriod
import Q484.HeightFull.ChosenSignedPointModel
import Q484.Division.IntegralNorm
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
open Q484.Height Q484.Crystal Q484.Signed.Direct
open scoped PeriodPair
set_option maxRecDepth 6000
set_option maxHeartbeats 3600000 in
theorem threeGridZeroLabelPriceN7 [DecidableEq ℂ] (periods : Finset PeriodPair) {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        let baseH := Real.log ((12*N^4:ℕ):ℝ) + Real.log (2*(bound*N)^3)
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let deg := D+2*H
        let T := Real.log (b:ℝ) + L + 2*cost + 2*(deg:ℝ)*baseH
        ∀ (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        ∀ {E : FinitePlace K → Type} [∀ v, NormedField (E v)] [∀ v, IsUltrametricDist (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        ∀ [AddCommGroup A] [DecidableEq A] (sample : Finset A), sample.Nonempty →
        ∀ c₀ : ℕ, (∀ v ∉ recv, ∀ x : A,
          (sample.filter fun y => x+y ∈ exc v).card ≤ c₀) →
        ∃ weight : A → InfinitePlace K → ℝ,
        (∀ v ∉ recv, ∀ x : A, (sample.filter fun y => x+y ∈ exc v).card ≤ c₀) ∧
        (let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * Ideal.span {((12*N^4:ℕ):𝓞 K)}^deg ≤ v.maximalIdeal.asIdeal ^ m) := by
  obtain ⟨bound,hbound,d,r,k,R,hd,hr,hR,h⟩ := threeGridZeroModelPriceN7 periods c P W u
  refine ⟨bound,hbound,d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm κ _ _ _ N hN D₀ E₀ e₀ card uniform integral
  let φ : K →+* ℂ :=
    (Classical.choice (inferInstance : Nonempty (NumberField.InfinitePlace K))).embedding
  have chooseB (i : ι) : ∃ β : (D₀ i).toAffine.Point → K,
      JetModelSlopeLaw (D₀ i) (E₀ i) (e₀ i) β := by
    obtain ⟨p,_,π,ker,coord,surj⟩ := uniform i φ
    exact jetModelSlope_periodPair (D₀ i) (E₀ i) (e₀ i) hN (card i) φ p π ker coord surj
  choose β₀ law using chooseB
  refine ⟨β₀, law, ?_⟩
  intro points ht z
  refine hall (A:=A) j f hf hi L hL hm N hN D₀ E₀ e₀ β₀ z law card uniform ?_ integral
  intro y i
  by_cases hzero : points y i = 0
  · left
    intro l
    simp only [z, hzero, if_true]
  · right
    refine ⟨points y i, ht y i, hzero, ?_⟩
    intro x a l
    simp only [z, if_neg hzero, x, a]
#print axioms threeGridZeroLabelPriceN7
end Q484.ChartPhysical
