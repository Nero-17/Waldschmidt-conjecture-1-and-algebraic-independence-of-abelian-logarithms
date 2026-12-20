import Q484.MixedSlots.ThreeGridValuationOfPlaceN7
import Q484.MixedSlots.ThreeGridMarkedPriceN7
open Q484.MixedSlots
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridFiniteTransportN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        (∀ y i (a : Fin 3) (w : FinitePlace K), w (((12*N^4:ℕ):K)*z y (i,a)) ≤ 1) →
        ∀ (M : ℝ), 1 ≤ M → (∀ (φ : K →+* ℂ) y a, ‖φ (z y a)‖ ≤ M * (N:ℝ)^3) →
        let Q := fun s => jetManyTransport c (fun t => (P t).map j) (fun t => (W t).map j) (f s) (j u) H
        let values := fun s y => eval (z y) (Q s)
        let B := Real.exp (L+cost)
        let deg := D+2*H
    let den := Ideal.span {((n*(12*N^4)^deg : ℕ):𝓞 K)}
    let r := fun _ : InfinitePlace K => Real.log (B*(M*(N:ℝ)^3)^deg)
    den ≠ ⊥ ∧ (∀ u y, IdealClears den (values u y)) ∧
    (∀ v, 0 ≤ r v) ∧ (∀ (v : InfinitePlace K) u y, ‖v.embedding (values u y)‖ ≤ Real.exp (r v)) ∧
    normalizedLogNorm den + coefficientCost ∅ (fun _ => 0) r =
      Real.log (n:ℝ) + Real.log B + (deg:ℝ)*(Real.log 12 + Real.log M + 7*Real.log (N:ℝ)) := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridTransportCostN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z N hN finite M hM arch Q values B deg den radii
  have integral := threeGridFiniteIntegralN7 z N
    (fun y i a => threeGridValuationOfPlaceN7 _ (finite y i a))
  have hNr : (1:ℝ) ≤ N := by exact_mod_cast hN
  have hprice : 1 ≤ M*(N:ℝ)^3 := one_le_mul_of_one_le_of_one_le hM (one_le_pow₀ hNr)
  obtain ⟨hne,hclear,hpos,hbound,heq⟩ :=
    hall (A := A) j f hf hi L hL hm z N hN integral (M*(N:ℝ)^3) hprice arch
  exact ⟨hne,hclear,hpos,hbound,heq.trans (threeGridPriceSevenN7 M B n deg N hM hN)⟩

#print axioms threeGridFiniteTransportN7
end Q484.ChartPhysical
