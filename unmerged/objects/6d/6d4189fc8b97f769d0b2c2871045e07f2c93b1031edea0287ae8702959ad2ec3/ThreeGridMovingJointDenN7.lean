import Q484.MixedSlots.ThreeGridMovingJointN7
import Q484.MixedSlots.ThreeGridMovingUnitN7
import Q484.MixedSlots.ThreeGridOnePlaceN7
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridMovingJointDenN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ (N a : ℕ), 0 < a → ∀ (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i,
          v.maximalIdeal.valuation K (((a*(12*N^4):ℕ):K) * z y i) ≤ 1) →
        let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * Ideal.span {((a*(12*N^4):ℕ):𝓞 K)}^deg ≤ v.maximalIdeal.asIdeal ^ m := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridOnePlaceN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z X hX hz M hM arch Q values deg weight T price N a _ha recv exc good
  refine hall (A := A) j f hf hi L hL hm z X hX hz M hM arch T price
    (Ideal.span {((a*(12*N^4):ℕ):𝓞 K)}) recv exc ?_
  intro v hv y hy
  obtain ⟨w,hw,t,ht⟩ := localizeDen v.maximalIdeal
    (fun i => ((a*(12*N^4):ℕ):K) * z y i) (good v hv y hy)
  refine ⟨w,(v.maximalIdeal.intValuation_eq_one_iff_mem_primeCompl w).mpr hw,?_⟩
  intro i
  apply idealClears_natCast
  rw [mul_left_comm, ht i]
  exact (t i).property

theorem threeGridMovingJointDenHeightN7 {K : Type} [Field K] [NumberField K]
    (n N a deg : ℕ) (hn : 0 < n) (hN : 0 < N) (ha : 0 < a) :
    normalizedLogNorm (Ideal.span {(n : 𝓞 K)} * Ideal.span {((a*(12*N^4):ℕ):𝓞 K)}^deg) =
    normalizedLogNorm (Ideal.span {(n : 𝓞 K)} * Ideal.span {((12*N^4:ℕ):𝓞 K)}^deg) +
      (deg:ℝ) * Real.log (a:ℝ) := by
  have split (b : ℕ) (hb : 0 < b) :
      normalizedLogNorm (Ideal.span {(n : 𝓞 K)} * Ideal.span {(b:𝓞 K)}^deg) =
      Real.log (n:ℝ) + deg * Real.log (b:ℝ) := by
    have q : (Ideal.absNorm (Ideal.span {(n : 𝓞 K)}) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (natCast_span_ne_bot hn))
    have x : (Ideal.absNorm (Ideal.span {(b : 𝓞 K)}) : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (mt Ideal.absNorm_eq_zero_iff.mp (natCast_span_ne_bot hb))
    have he : normalizedLogNorm (Ideal.span {(n : 𝓞 K)} * Ideal.span {(b:𝓞 K)}^deg) =
        normalizedLogNorm (Ideal.span {(n : 𝓞 K)}) + deg * normalizedLogNorm (Ideal.span {(b:𝓞 K)}) := by
      unfold normalizedLogNorm
      rw [map_mul,map_pow,Nat.cast_mul,Nat.cast_pow,Real.log_mul q (pow_ne_zero deg x),
        Real.log_pow,add_div,mul_div_assoc]
    simpa only [normalizedLogNorm_natCast] using he
  rw [split _ (by positivity),split _ (by positivity),Nat.cast_mul,
    Real.log_mul (by positivity) (by positivity)]
  ring

#print axioms threeGridMovingJointDenN7
#print axioms threeGridMovingJointDenHeightN7
end Q484.ChartPhysical
