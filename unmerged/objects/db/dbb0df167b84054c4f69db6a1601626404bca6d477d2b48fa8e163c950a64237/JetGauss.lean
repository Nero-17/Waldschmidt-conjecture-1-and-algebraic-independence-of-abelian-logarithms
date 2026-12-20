import Q484.Local.Tail

namespace Q484.CrystalFull
open MvPowerSeries

variable {σ K : Type*} [NormedField K] [IsUltrametricDist K]

structure JetRadius (σ : Type*) where
  weight : (σ →₀ ℕ) → ℝ
  zero : weight 0 = 1
  nonnegative : ∀ d, 0 ≤ weight d
  add : ∀ d e, weight (d + e) = weight d * weight e

def JetRadius.Bound (r : JetRadius σ) (f : MvPowerSeries σ K) (M : ℝ) : Prop :=
  ∀ d, ‖coeff d f‖ * r.weight d ≤ M

variable {r : JetRadius σ} {f g : MvPowerSeries σ K} {M N : ℝ}

theorem JetRadius.Bound.nonneg (h : r.Bound f M) : 0 ≤ M :=
  (mul_nonneg (norm_nonneg _) (r.nonnegative 0)).trans (h 0)

theorem jet_sum_weight {ι : Type*} (s : Finset ι) (a : ι → K) {w : ℝ}
    (hw : 0 ≤ w) (hM : 0 ≤ M) (h : ∀ i ∈ s, ‖a i‖ * w ≤ M) :
    ‖∑ i ∈ s, a i‖ * w ≤ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using hM
  | @insert i s hi ih =>
    rw [Finset.sum_insert hi]
    apply (mul_le_mul_of_nonneg_right (IsUltrametricDist.norm_add_le_max _ _) hw).trans
    rw [max_mul_of_nonneg _ _ hw]
    exact max_le (h _ (Finset.mem_insert_self _ _)) (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem JetRadius.Bound.mul (hf : r.Bound f M) (hg : r.Bound g N) :
    r.Bound (f * g) (M*N) := by
  classical
  intro d
  rw [coeff_mul]
  apply jet_sum_weight _ _ (r.nonnegative _) (mul_nonneg hf.nonneg hg.nonneg)
  intro p hp
  have eq : p.1 + p.2 = d := Finset.HasAntidiagonal.mem_antidiagonal.mp hp
  rw [norm_mul,← eq,r.add,mul_mul_mul_comm]
  exact mul_le_mul (hf _) (hg _) (mul_nonneg (norm_nonneg _) (r.nonnegative _)) hf.nonneg

theorem JetRadius.constant (r : JetRadius σ) (a : K) : r.Bound (C a) ‖a‖ := by
  classical
  intro d
  by_cases hd : d = 0
  · simp [hd,r.zero]
  · simp [coeff_C,hd]

theorem JetRadius.Bound.pow (hf : r.Bound f M) (n : ℕ) : r.Bound (f ^ n) (M ^ n) := by
  induction n with
  | zero => simpa using r.constant (1 : K)
  | succ n ih =>
    rw [pow_succ,pow_succ]
    exact ih.mul hf

theorem JetRadius.prod {ι : Type*} (s : Finset ι) (f : ι → MvPowerSeries σ K)
    (B : ι → ℝ) (hf : ∀ i ∈ s, r.Bound (f i) (B i)) :
    r.Bound (∏ i ∈ s, f i) (∏ i ∈ s, B i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using r.constant (1 : K)
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi,Finset.prod_insert hi]
    exact (hf _ (Finset.mem_insert_self _ _)).mul (ih fun j hj => hf j (Finset.mem_insert_of_mem hj))

end Q484.CrystalFull

