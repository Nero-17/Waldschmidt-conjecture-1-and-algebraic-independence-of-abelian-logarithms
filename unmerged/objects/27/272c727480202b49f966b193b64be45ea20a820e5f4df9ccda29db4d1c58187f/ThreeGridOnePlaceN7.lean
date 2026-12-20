import Q484.MixedSlots.ThreeGridMovingTransportCostN7
import Q484.MixedSlots.ThreeShiftLocalDenN6
namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridOnePlaceN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ (J : Ideal (𝓞 K)) (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∃ a : 𝓞 K,
          v.maximalIdeal.intValuation a = 1 ∧
          ∀ i, IdealClears J (algebraMap (𝓞 K) K a * z y i)) →
        let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * J^deg ≤ v.maximalIdeal.asIdeal ^ m := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridMovingTransportCostN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z X hX hz M hM arch Q values deg weight T price J recv exc good rowDen
  let Z := fun y => maximalDen (z y)
  have hZ : ∀ y, Z y ≠ ⊥ := fun y => maximalDen_ne_bot (hX y) (hz y)
  have priceZ (y : A) : Real.log (b:ℝ) + cost + deg * normalizedLogNorm (Z y) +
      coefficientCost ∅ (fun _ => 0) (weight y) ≤ T := by
    refine le_trans (add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg deg))) le_rfl) (price y)
    exact normalizedLogNorm_antitone (hX y) (le_maximalDen (hz y))
  obtain ⟨hne,hclear,hpos,hbound,hprice⟩ :=
    hall (A:=A) j f hf hi L hL hm z Z hZ (fun y => maximalDen_clears (z y)) M hM arch T priceZ
  let I := Ideal.span {(n : 𝓞 K)}
  have localClear (v : FinitePlace K) (hv : v ∉ recv) (y : A) (hy : y ∉ exc v) :
      ∃ a : 𝓞 K, v.maximalIdeal.intValuation a = 1 ∧
        ∀ s, IdealClears (I * J^deg) (algebraMap (𝓞 K) K a * values s y) := by
    obtain ⟨a,ha,hs⟩ := good v hv y hy
    refine ⟨a^deg, by rw [map_pow,ha,one_pow], ?_⟩
    have hsub : J * Ideal.span {a} ≤ Z y := by
      refine Ideal.mul_le.mpr ?_
      intro x hx t ht
      obtain ⟨q,rfl⟩ := Ideal.mem_span_singleton.mp ht
      rw [← mul_assoc,mul_comm (x*a)]
      apply (Z y).mul_mem_left
      intro i
      rw [map_mul,mul_assoc]
      exact hs i x hx
    have hpow (m : ℕ) : (J * Ideal.span {a})^m ≤ (Z y)^m := by
      induction m with
      | zero => simp
      | succ m ih => rw [pow_succ,pow_succ]; exact Ideal.mul_mono ih hsub
    intro s x hx
    rw [← mul_assoc,← map_mul]
    apply hclear s y
    have hh : I * J^deg * Ideal.span {a}^deg ≤ I * (Z y)^deg := by
      rw [mul_assoc,← mul_pow]
      exact Ideal.mul_mono le_rfl (hpow deg)
    exact hh (Ideal.mul_mem_mul hx (Ideal.pow_mem_pow (Ideal.subset_span (Set.mem_singleton a)) deg))
  obtain ⟨hne',hclear',hnorm,hord⟩ := threeShiftLocalDenN6 (fun y s => values s y)
    (fun y => I * Z y^deg) (I * J^deg) hne (fun y s => hclear s y) recv exc localClear
  exact ⟨hne',fun s y => hclear' y s,hpos,hbound,
    fun y => (add_le_add (hnorm y) le_rfl).trans (hprice y),hord⟩
#print axioms threeGridOnePlaceN7
end Q484.ChartPhysical
