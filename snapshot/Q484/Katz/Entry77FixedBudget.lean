import Q484.Katz.Entry77SplitDegree

namespace Q484.Katz
open MvPowerSeries
variable {σ ι F K : Type} [CommSemiring F] [NormedField K] [IsUltrametricDist K]
set_option maxHeartbeats 2000000

private theorem entry77SeriesMul {J : ℕ} {C : ℝ} {a b : ℕ} (x y : MvPowerSeries σ K)
    (hx : ∀ d : σ →₀ ℕ, d.degree ≤ J → ‖coeff d x‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+a)))
    (hy : ∀ d : σ →₀ ℕ, d.degree ≤ J → ‖coeff d y‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+b)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖coeff d (x*y)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+((a+b:ℕ):ℝ))) := by
  classical
  rw [coeff_mul]
  apply IsUltrametricDist.norm_sum_le_of_forall_le_of_nonneg (by positivity)
  intro z hz
  have hs : z.1.degree + z.2.degree = d.degree := by
    rw [← map_add, Finset.HasAntidiagonal.mem_antidiagonal.mp hz]
  rw [norm_mul]
  refine (mul_le_mul (hx z.1 (by omega)) (hy z.2 (by omega)) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2), ← hs, Nat.cast_add, Nat.cast_add]
  exact le_of_eq (congrArg (fun t : ℝ => (2:ℝ)^t) (by ring))

private theorem entry77SeriesOne (J : ℕ) (C : ℝ) (d : σ →₀ ℕ) (_ : d.degree ≤ J) :
    ‖coeff d (1 : MvPowerSeries σ K)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+(↑(0:ℕ):ℝ))) := by
  classical
  by_cases h : d = 0
  · simp [h]
  · rw [coeff_one, if_neg h, norm_zero]
    positivity

theorem entry77SeriesProd (x : ι → MvPowerSeries σ K) (J : ℕ) (C : ℝ)
    (hx : ∀ i (d : σ →₀ ℕ), d.degree ≤ J → ‖coeff d (x i)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+1)))
    (m : ι →₀ ℕ) (s : Finset ι) :
    ∀ d : σ →₀ ℕ, d.degree ≤ J → ‖coeff d (∏ i ∈ s, x i ^ m i)‖ ≤
      (2:ℝ)^(C*((d.degree:ℝ)+((∑ i ∈ s, m i : ℕ):ℝ))) := by
  classical
  have hp (i : ι) (n : ℕ) : ∀ d : σ →₀ ℕ, d.degree ≤ J →
      ‖coeff d (x i ^ n)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+(n:ℝ))) := by
    induction n with
    | zero => rw [pow_zero]; exact entry77SeriesOne J C
    | succ n ih =>
      rw [pow_succ]
      exact entry77SeriesMul (a:=n) (b:=1) _ _ ih (by simpa using hx i)
  induction s using Finset.induction_on with
  | empty => rw [Finset.prod_empty,Finset.sum_empty]; exact entry77SeriesOne J C
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.sum_insert hi]
    exact entry77SeriesMul _ _ (hp i _) ih

theorem entry77FixedBudget (q : MvPolynomial Entry77Vars F) (φ : F →+* K)
    (x : Entry77FixedVars → MvPowerSeries σ K) (J : ℕ) (A C : ℝ) (hC : 0 ≤ C)
    {m : Entry77Vars →₀ ℕ} (hm : m ∈ q.support) (ha : ‖φ (q.coeff m)‖ ≤ (2:ℝ)^A)
    (hx : ∀ i (d : σ →₀ ℕ), d.degree ≤ J → ‖coeff d (x i)‖ ≤ (2:ℝ)^(C*((d.degree:ℝ)+1)))
    (d : σ →₀ ℕ) (hd : d.degree ≤ J) :
    ‖coeff d (MvPolynomial.eval₂Hom (MvPowerSeries.C.comp φ) x (entry77Fixed q m))‖ ≤
      (2:ℝ)^(A+C*((J:ℝ)+q.totalDegree)) := by
  classical
  let n := Finsupp.equivFunOnFinite.symm (entry77FixedPoint m)
  have hn : (∑ i ∈ n.support, n i) ≤ q.totalDegree := by
    have h := MvPolynomial.le_totalDegree hm
    rw [Finsupp.sum_fintype _ _ (by simp), ← Equiv.sum_comp entry77SplitEquiv,
      Fintype.sum_sum_type] at h
    change n.sum (fun _ j => j) ≤ _
    rw [Finsupp.sum_fintype _ _ (by simp)]
    exact Nat.le_trans (Nat.le_add_right _ _) h
  unfold entry77Fixed
  rw [MvPolynomial.eval₂Hom_monomial, RingHom.comp_apply, coeff_C_mul, norm_mul]
  refine (mul_le_mul ha (entry77SeriesProd x J C hx n n.support d hd) (norm_nonneg _) (by positivity)).trans ?_
  rw [← Real.rpow_add (by norm_num : (0:ℝ)<2)]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (add_le_add (Nat.cast_le.mpr hd) (Nat.cast_le.mpr hn)) hC))

#print axioms entry77FixedBudget
end Q484.Katz
