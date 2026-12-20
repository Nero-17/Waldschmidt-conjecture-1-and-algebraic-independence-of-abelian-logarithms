import Q484.MixedSlots.ThreeGridMovingJointDenN7
import Q484.MixedSlots.ThreeGridTransportCostN7
namespace Q484.MixedSlots
theorem threeGridMarkedPriceN7 {I W : Type*} [Fintype I]
    (δ : I → ℝ) (hd : ∀ i, 0 < δ i)
    (good : I → ℕ → W → Prop) (f : I → ℕ → W → ℂ)
    (bound : ∀ i, ∃ C : ℝ, 1 ≤ C ∧ ∀ N : ℕ, 0 < N → ∀ w, good i N w →
      ‖f i N w‖ ≤ C / (δ i / (3 * N))^3) :
    ∃ M : ℝ, 1 ≤ M ∧ ∀ i (N : ℕ), 0 < N → ∀ w, good i N w →
      ‖f i N w‖ ≤ M * (N : ℝ)^3 := by
  classical
  choose C hc h using bound
  let price (i : I) := C i * (3 / δ i)^3
  have pos (i : I) : 0 ≤ price i := by
    have hci := (zero_le_one : (0 : ℝ) ≤ 1).trans (hc i)
    have hdi := hd i
    unfold price
    positivity
  refine ⟨1 + ∑ i, price i, le_add_of_nonneg_right (Finset.sum_nonneg fun i _ => pos i), ?_⟩
  intro i N hn w hw
  have hi : price i ≤ ∑ j, price j :=
    Finset.single_le_sum (f := price) (fun j _ => pos j) (Finset.mem_univ i)
  calc
    ‖f i N w‖ ≤ C i / (δ i / (3 * N))^3 := h i N hn w hw
    _ = price i * (N : ℝ)^3 := by
      unfold price
      have hdi := (hd i).ne'
      have hni : (N : ℝ) ≠ 0 := by exact_mod_cast hn.ne'
      field_simp
      <;> ring
    _ ≤ (1 + ∑ j, price j) * (N : ℝ)^3 :=
      mul_le_mul_of_nonneg_right (hi.trans (le_add_of_nonneg_left zero_le_one)) (by positivity)

theorem threeGridPriceSevenN7
    (M B : ℝ) (n deg N : ℕ) (hM : 1 ≤ M) (hN : 0 < N) :
    Real.log (n : ℝ) + (deg : ℝ) * Real.log ((12*N^4 : ℕ) : ℝ) +
      Real.log B + (deg : ℝ) * Real.log (M * (N : ℝ)^3) =
    Real.log (n : ℝ) + Real.log B +
      (deg : ℝ) * (Real.log 12 + Real.log M + 7 * Real.log (N : ℝ)) := by
  have hp : 0 < M := lt_of_lt_of_le zero_lt_one hM
  have h12 : Real.log ((12*N^4 : ℕ) : ℝ) = Real.log 12 + 4 * Real.log (N : ℝ) := by
    push_cast
    rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]
    norm_num
  rw [h12, Real.log_mul hp.ne' (by positivity), Real.log_pow]
  push_cast
  ring
#print axioms threeGridMarkedPriceN7
#print axioms threeGridPriceSevenN7
end Q484.MixedSlots

namespace Q484.ChartPhysical
open Q484.Local Q484.Smooth NumberField Q484.Division Q484.CrystalFull MvPolynomial
open Q484.MixedSlots IsDedekindDomain
open scoped NumberField
set_option maxHeartbeats 2400000 in
theorem threeGridMarkedJointPriceN7 {ι σ F : Type} [Fintype ι] [Fintype σ] [Field F] [NumberField F]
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
        ∀ (N a : ℕ), 0 < N → 0 < a → ∀ (recv : Set (FinitePlace K)) (exc : FinitePlace K → Finset A),
        (∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ i,
          v.maximalIdeal.valuation K (((a*(12*N^4):ℕ):K) * z y i) ≤ 1) →
        let rowDen := fun y => maximalDen (fun s => values s y)
        (∀ y, rowDen y ≠ ⊥) ∧ (∀ s y, IdealClears (rowDen y) (values s y)) ∧
        (∀ y v, 0 ≤ weight y v) ∧
        (∀ (v : InfinitePlace K) s y, ‖v.embedding (values s y)‖ ≤ Real.exp (weight y v)) ∧
        (∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) ≤ T) ∧
        (∀ (U c₀ : ℝ), normalizedLogNorm (Ideal.span {(n : 𝓞 K)} *
          Ideal.span {((12*N^4:ℕ):𝓞 K)}^deg) ≤ U + c₀*((D:ℝ)+H) →
          ∀ y, normalizedLogNorm (rowDen y) + coefficientCost ∅ (fun _ => 0) (weight y) +
            normalizedLogNorm (Ideal.span {(n : 𝓞 K)} * Ideal.span {((a*(12*N^4):ℕ):𝓞 K)}^deg) ≤
            T + U + (c₀ + 2*Real.log (a:ℝ))*((D:ℝ)+H)) ∧
        ∀ v ∉ recv, ∀ y, y ∉ exc v → ∀ m : ℕ,
          rowDen y ≤ v.maximalIdeal.asIdeal ^ m →
          Ideal.span {(n : 𝓞 K)} * Ideal.span {((a*(12*N^4):ℕ):𝓞 K)}^deg ≤ v.maximalIdeal.asIdeal ^ m := by
  obtain ⟨d,r,k,R,hd,hr,hR,h⟩ := threeGridMovingJointDenN7 c P W u
  refine ⟨d,r,k,R,hd,hr,hR,?_⟩
  intro D H b hb n cost
  obtain ⟨hn,hlog,hall⟩ := h D H b hb
  refine ⟨hn,hlog,?_⟩
  intro K A S _ _ j f hf hi L hL hm z X hX hz M hM arch Q values deg weight T price N a hN ha recv exc good
  obtain ⟨hne,hclear,hpos,hbound,hprice,hord⟩ :=
    hall (A:=A) j f hf hi L hL hm z X hX hz M hM arch T price N a ha recv exc good
  refine ⟨hne,hclear,hpos,hbound,hprice,?_,hord⟩
  intro U c₀ hbase y
  rw [threeGridMovingJointDenHeightN7 n N a deg hn hN ha]
  have hlogA : 0 ≤ Real.log (a:ℝ) := Real.log_nonneg (by exact_mod_cast ha)
  have hdeg : (deg:ℝ) ≤ 2*((D:ℝ)+H) := by
    unfold deg
    push_cast
    linarith [Nat.cast_nonneg (α:=ℝ) D]
  refine (add_le_add (hprice y) (add_le_add hbase (mul_le_mul_of_nonneg_right hdeg hlogA))).trans ?_
  exact le_of_eq (by ring)
#print axioms threeGridMarkedJointPriceN7
end Q484.ChartPhysical
