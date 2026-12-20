import Q484.MixedSlots.ThreeGridPolynomialCostN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridTransportCostN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ (z : A → ι × Fin 3 → K) (N : ℕ), 0 < N →
        (∀ y i, IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,0)) ∧
          IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,1)) ∧ IsIntegral ℤ (((12*N^4:ℕ):K)*z y (i,2))) →
        ∀ (M : ℝ), 1 ≤ M → (∀ (φ : K →+* ℂ) y a, ‖φ (z y a)‖ ≤ M) →
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*M^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + deg * Real.log ((12*N^4:ℕ):ℝ) + Real.log B + deg * Real.log M := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := jetManyTransport_exact_heightN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z N hN integral M hM arch Q values B deg
  have ht := fun s => hall K j (f s) (hf s) (hi s)
  have hcost : 0 ≤ cost := by
    have hpos : 0 ≤ Real.log ((H:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) H])
    unfold cost
    positivity
  refine threeGridPolynomialCostN7 z N deg n hn hN integral M hM arch Q
    (fun s => (ht s).2.1) (fun s => (ht s).1) B (Real.one_le_exp_iff.mpr (add_nonneg hL hcost)) ?_
  intro φ s
  apply le_trans (le_max_right 1 _)
  apply (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp
  exact ((ht s).2.2 φ).trans (add_le_add (hm φ s) le_rfl)
#print axioms threeGridTransportCostN7
end Q484.ChartPhysical
