import Q484.HeightGrid.SeriesInverseJet
import Q484.HeightGrid.JetMarkedLayer

namespace Q484.HeightGrid
open MvPolynomial
noncomputable section
variable {F I J K V : Type} [Field F] [NormedField K]

/-- The j-th summand of X has xi order j. The cutoff is imposed on the
sum of the orders, not separately on each of the n factors. -/
def xiPower {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F) (n k : ℕ) :=
  ∑ u ∈ (Finset.univ : Finset (Fin n → Fin (L+1))).filter
    (fun u => ∑ i, (u i).val ≤ k), ∏ i, X₀ (u i)

theorem xiPower_full {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F) (n k : ℕ)
    (h : n * L ≤ k) : xiPower X₀ n k = (∑ j, X₀ j)^n := by
  have hu (u : Fin n → Fin (L+1)) : ∑ i, (u i).val ≤ k := by
    refine le_trans ?_ h
    simpa using Finset.sum_le_sum (s := Finset.univ)
      (fun i _ => (Nat.le_of_lt_succ (u i).isLt))
  unfold xiPower
  rw [Finset.filter_true_of_mem (fun u _ => hu u)]
  have he : (∑ j, X₀ j)^n = ∏ _i : Fin n, ∑ j, X₀ j := by simp
  rw [he, Finset.prod_univ_sum, Fintype.piFinset_univ]

theorem xiPower_degree {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val) (n k : ℕ) :
    (xiPower X₀ n k).totalDegree ≤ k := by
  unfold xiPower
  refine (totalDegree_finsetSum _ _).trans (Finset.sup_le fun u hu => ?_)
  exact (totalDegree_finsetProd _ _).trans
    ((Finset.sum_le_sum (fun i _ => hd (u i))).trans (Finset.mem_filter.mp hu).2)

theorem xiPower_norm {L : ℕ} (X₀ : Fin (L+1) → MvPolynomial V F)
    (φ : MvPolynomial V F →+* K) (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M) (n k : ℕ) :
    ‖φ (xiPower X₀ n k)‖ ≤ M^n := by
  classical
  unfold xiPower
  rw [map_sum]
  suffices ∀ s : Finset (Fin n → Fin (L+1)), ‖∑ u ∈ s, φ (∏ i, X₀ (u i))‖ ≤ M^n from this _
  intro s
  induction s using Finset.induction_on with
  | empty => simp only [Finset.sum_empty, norm_zero]; positivity
  | @insert u s hu ih =>
    rw [Finset.sum_insert hu]
    refine (ultra _ _).trans (max_le ?_ ih)
    rw [map_prod, norm_prod]
    simpa using Finset.prod_le_prod₀ (s := Finset.univ)
      (fun i _ => norm_nonneg (φ (X₀ (u i)))) (fun i _ => hx (u i))

variable {L : ℕ}
def stationInverse (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (k : ℕ) : MarkSeries I J F Unit where
  terms h := if h = 0 then ∅ else {()}
  jet h _ := -xiPower X₀ (h-1) k
  index _ _ _ := .inr i

theorem stationInverse_degree (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (hd : ∀ j, (X₀ j).totalDegree ≤ j.val) (k h : ℕ) (u : Unit) :
    ((stationInverse i X₀ k).jet h u).totalDegree ≤ k := by
  simpa [stationInverse] using xiPower_degree X₀ hd (h-1) k

theorem stationInverse_layer (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (k : ℕ) (c : I → F) (n : ℕ) :
    (stationInverse i X₀ k).layer c (n+1) =
      -(C (c i)^(n+1) * xiPower X₀ n k) := by
  simp [stationInverse, MarkSeries.layer, markedLayer, smallCoordinate, mul_comm]

theorem stationInverse_norm (i : I) (X₀ : Fin (L+1) → MvPolynomial (MarkParam I J) F)
    (φ : MvPolynomial (MarkParam I J) F →+* K)
    (ultra : ∀ a b : K, ‖a + b‖ ≤ max ‖a‖ ‖b‖)
    {M : ℝ} (hm : 0 ≤ M) (hx : ∀ j, ‖φ (X₀ j)‖ ≤ M)
    (R : MarkParam I J → ℝ) (hr : 0 ≤ R (.inr i)) (hrm : M * R (.inr i) ≤ 1)
    (k h : ℕ) (u : Unit) (hu : u ∈ (stationInverse i X₀ k).terms h) :
    ‖φ ((stationInverse i X₀ k).jet h u)‖ *
      ∏ j, R ((stationInverse i X₀ k).index h u j) ≤ R (.inr i) := by
  cases h with
  | zero => simp [stationInverse] at hu
  | succ n =>
    simp only [stationInverse, Nat.add_sub_cancel, map_neg, norm_neg, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin]
    refine (mul_le_mul_of_nonneg_right (xiPower_norm X₀ φ ultra hm hx n k) (pow_nonneg hr _)).trans ?_
    rw [pow_succ, ← mul_assoc, ← mul_pow]
    exact mul_le_of_le_one_left hr (pow_le_one₀ (mul_nonneg hm hr) hrm)

end
end Q484.HeightGrid
