import Q484.MixedSlots.ThreeGridMovingJointLocalN7
import Q484.MixedSlots.ThreeGridMovingJointN7
import Q484.MixedSlots.ThreeGridMovingUnitN7
import Q484.MixedSlots.ThreeGridOnePlaceN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
theorem threeGridValuationAtN7 {K : Type} [Field K] [NumberField K]
    (v : FinitePlace K) (x : K) (h : v x ≤ 1) : v.maximalIdeal.valuation K x ≤ 1 := by
  rw [← FinitePlace.norm_embedding_eq v x] at h
  have ht := (Valued.toNormedField.norm_le_one_iff
    (Γ₀ := WithZero (Multiplicative ℤ)) (x := FinitePlace.embedding v.maximalIdeal x)).mp h
  simpa [FinitePlace.embedding_apply] using ht

set_option maxHeartbeats 2400000 in
theorem threeGridMovingJointNormN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
    (c : ι → σ) (P W : σ → Polynomial F) (u : F) :
    ∃ d r k : ℕ, ∃ R : ℝ, 0 < d ∧ 0 < r ∧ 0 ≤ R ∧
      ∀ (D H b : ℕ), 0 < b →
      let n := r^(D+H*k)*(H.factorial*d^H*b)
      let cost := (H:ℝ)*Real.log ((H:ℝ)+2)+R*((D:ℝ)+H)
      0 < n ∧ Real.log n ≤ Real.log b + cost ∧
      ∀ {K A S : Type} [Field K] [NumberField K] (j : F →+* K)
        (f : S → MvPolynomial (ι × Fin 3) K), (∀ s, (f s).totalDegree ≤ D) →
        (∀ s, C (b:K)*f s ∈ jetIntegral _ (integralClosure ℤ K).toSubring) →
        ∀ (L : ℝ), 0 ≤ L →
        (∀ (φ : K →+* ℂ) s, Real.log (max 1 (simplexMass (MvPolynomial.map φ (f s)))) ≤ L) →
        ∀ (z : A → ι × Fin 3 → K) (X : A → Ideal (𝓞 K)), (∀ y, X y ≠ ⊥) →
        (∀ y i, IdealClears (X y) (z y i)) →
        ∀ (M : A → InfinitePlace K → ℝ), (∀ y v, 1 ≤ M y v) →
        (∀ (v : InfinitePlace K) y a, ‖v.embedding (z y a)‖ ≤ M y v) →
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let deg := D+2*H
        let weight := fun y v => (L+cost) + deg * Real.log (M y v)
        ∀ T : ℝ, (∀ y, Real.log (b:ℝ) + cost + deg * normalizedLogNorm (X y) +
          coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) →
        ∀ (N : ℕ) (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        ∀ {E : FinitePlace K → Type} [∀ v, NormedField (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i,
          ‖12*(N:E v)^4*e v (z y (i,0))‖ ≤ 1 ∧
          ‖12*(N:E v)^4*e v (z y (i,1))‖ ≤ 1) →
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i, v.maximalIdeal.valuation K (((12*N^4:ℕ):K)*z y (i,2)) ≤ 1) →
        let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * Ideal.span {((12*N^4:ℕ):𝓞 K)}^deg ≤ v.maximalIdeal.asIdeal ^ m := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridMovingJointLocalN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z X hX hz M hM arch Q values deg weight T price N recv exc E _ e he xy beta
  refine hall (A := A) j f hf hi L hL hm z X hX hz M hM arch T price N recv exc ?_
  intro v hv y hy a

  obtain ⟨i,t⟩ := a
  fin_cases t
  · apply threeGridValuationAtN7
    change v (((12*N^4:ℕ):K)*z y (i,0)) ≤ 1
    rw [he, map_mul, map_natCast]
    push_cast
    exact (xy v hv y hy i).1
  · apply threeGridValuationAtN7
    change v (((12*N^4:ℕ):K)*z y (i,1)) ≤ 1
    rw [he, map_mul, map_natCast]
    push_cast
    exact (xy v hv y hy i).2
  · exact beta v hv y hy i

#print axioms threeGridMovingJointNormN7
end Q484.ChartPhysical
