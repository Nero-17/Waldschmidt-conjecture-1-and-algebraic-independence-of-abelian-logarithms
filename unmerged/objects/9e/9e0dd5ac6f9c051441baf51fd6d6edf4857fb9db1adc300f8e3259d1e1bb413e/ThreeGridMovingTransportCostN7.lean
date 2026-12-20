import Q484.MixedSlots.ThreeGridHorizontalHeightN7
import Q484.MixedSlots.ThreeGridMovingPolynomialCostN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridMovingTransportCostN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        let den := fun y => Ideal.span {(n : 𝓞 K)} * X y^deg
        let weight := fun y v => (L+cost) + deg * Real.log (M y v)
        ∀ T : ℝ, (∀ y, Real.log (b:ℝ) + cost + deg * normalizedLogNorm (X y) +
          coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) →
        (∀ y, den y ≠ ⊥) ∧ (∀ s y, IdealClears (den y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        ∀ y, normalizedLogNorm (den y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := jetManyTransport_exact_heightN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z X hX hz M hM arch Q values deg den weight T price
  have ht := fun s => hall K j (f s) (hf s) (hi s)
  have hcost : 0 ≤ cost := by
    have hpos : 0 ≤ Real.log ((H:ℝ)+2) := Real.log_nonneg (by linarith [Nat.cast_nonneg (α:=ℝ) H])
    unfold cost
    positivity
  have hc (s : S) (t : (ι × Fin 3) →₀ ℕ) (_ : t ∈ (Q s).support) :
      IdealClears (Ideal.span {(n : 𝓞 K)}) ((Q s).coeff t) := by
    apply idealClears_natCast
    rw [← coeff_C_mul]
    exact (ht s).2.1 t
  have mass (v : InfinitePlace K) (s : S) :
      simplexMass (MvPolynomial.map v.embedding (Q s)) ≤ Real.exp (L+cost) := by
    apply le_trans (le_max_right 1 _)
    apply (Real.log_le_iff_le_exp (lt_of_lt_of_le zero_lt_one (le_max_left _ _))).mp
    exact ((ht s).2.2 v.embedding).trans (add_le_add (hm v.embedding s) le_rfl)
  have hprice (y : A) : normalizedLogNorm (Ideal.span {(n : 𝓞 K)}) +
      deg * normalizedLogNorm (X y) + coefficientCost ∅ (fun _ => 0)
        (fun v => Real.log (Real.exp (L+cost)) + deg * Real.log (M y v)) ≤ T := by
    rw [normalizedLogNorm_natCast,Real.log_exp]
    exact (add_le_add (add_le_add hlog le_rfl) le_rfl).trans (price y)
  have hfinal := threeGridMovingPolynomialCostN7 z deg (Ideal.span {(n : 𝓞 K)}) X
    (natCast_span_ne_bot hn) hX hz M hM arch Q hc (fun s => (ht s).1)
    (fun _ => Real.exp (L+cost)) (fun _ => Real.one_le_exp_iff.mpr (add_nonneg hL hcost))
    mass T hprice
  simp only [Real.log_exp] at hfinal
  exact hfinal
#print axioms threeGridMovingTransportCostN7
end Q484.ChartPhysical
