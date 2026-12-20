import Q484.Local.EnvelopeIdeal
import Q484.MixedSlots.ThreeGridZeroSamplePriceN7
import Q484.MixedSlots.ThreeGridMovingJointNormN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridMarkedHeightN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ (z : A → ι × Fin 3 → K) (baseH : ℝ),
        (∀ y, jointEnvelope (K:=K) (fun x => ∃ i, z y i = x) baseH) →
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let deg := D+2*H
        let T := Real.log (b:ℝ) + L + 2*cost + 2*(deg:ℝ)*baseH
        ∀ (N : ℕ) (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        ∀ {E : FinitePlace K → Type} [∀ v, NormedField (E v)]
          (e : ∀ v, K →+* E v), (∀ v x, v x = ‖e v x‖) →
        ∀ [AddCommGroup A] [DecidableEq A] (sample : Finset A), sample.Nonempty →
        ∀ c₀ : ℕ, (∀ v ∉ recv, ∀ x : A,
          (sample.filter fun y => x+y ∈ exc v).card ≤ c₀ ∧
          ∀ y ∈ sample, x+y ∉ exc v → ∀ i, ∀ l : Fin 3,
            ‖12*(N:E v)^4*e v (z (x+y) (i,l))‖ ≤ 1) →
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
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridZeroSamplePriceN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z baseH hx Q values deg T N recv exc E _ e he _ _ sample hs c₀ bounds
  classical
  choose X hX hnorm hz using fun y => (hx y).ideal
  choose fin arch hf₀ ha₀ hfin harch hcost using hx
  let M := fun y v => Real.exp (arch y v)
  let weight := fun y v => (L+cost) + deg * Real.log (M y v)
  have price (y : A) : Real.log (b:ℝ) + cost + deg * normalizedLogNorm (X y) +
      coefficientCost ∅ (fun _ => 0) (weight y) ≤ T := by
    have hA : coefficientCost ∅ (fun _ : FinitePlace K => 0) (arch y) ≤ baseH := by
      simpa only [coefficientCost, Finset.sum_empty] using hcost y ∅
    have hW : coefficientCost ∅ (fun _ : FinitePlace K => 0) (weight y) =
        (L+cost) + deg * coefficientCost ∅ (fun _ : FinitePlace K => 0) (arch y) := by
      simp only [coefficientCost, Finset.sum_empty, zero_add, weight, M, Real.log_exp]
      simp only [mul_add _ (L + cost), Finset.sum_add_distrib]
      rw [← Finset.sum_mul, infinite_weight_normalized, one_mul, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl
      intro v _
      ring
    rw [hW]
    unfold T
    linarith only [mul_le_mul_of_nonneg_left (hnorm y) (Nat.cast_nonneg (α:=ℝ) deg),
      mul_le_mul_of_nonneg_left hA (Nat.cast_nonneg (α:=ℝ) deg)]
  refine ⟨weight,?_⟩
  exact hall (A:=A) j f hf hi L hL hm z X hX (fun y i => hz y _ ⟨i,rfl⟩)
    M (fun y v => Real.one_le_exp_iff.mpr (ha₀ y v))
    (fun v y i => harch y v _ ⟨i,rfl⟩) T price N recv exc e he sample hs c₀ bounds

#print axioms threeGridMarkedHeightN7
end Q484.ChartPhysical
