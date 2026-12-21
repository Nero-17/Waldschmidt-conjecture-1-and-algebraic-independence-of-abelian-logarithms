import JACNSevenRadius

namespace Q484.AddGauss
variable {K : Type*} [NormedField K] [IsUltrametricDist K]

private theorem jad_mul {a b u v : K} {M D : ℝ} {i j : ℕ}
    (hm : 0 < M) (hd : 0 ≤ D)
    (ha : ‖a‖ ≤ M ^ i) (hv : ‖v‖ ≤ M ^ j)
    (hab : ‖a - b‖ * M ≤ M ^ i * D)
    (huv : ‖u - v‖ * M ≤ M ^ j * D) :
    ‖a * u - b * v‖ * M ≤ M ^ (i + j) * D := by
  rw [show a * u - b * v = a * (u - v) + (a - b) * v by ring, pow_add]
  apply (le_div_iff₀ hm).mp
  refine (IsUltrametricDist.norm_add_le_max _ _).trans (max_le ?_ ?_)
  · apply (le_div_iff₀ hm).mpr
    rw [norm_mul, mul_assoc]
    exact (mul_le_mul ha huv (mul_nonneg (norm_nonneg _) hm.le)
      (pow_nonneg hm.le _)).trans_eq (by ring)
  · apply (le_div_iff₀ hm).mpr
    rw [norm_mul, mul_right_comm]
    exact (mul_le_mul hab hv (norm_nonneg _) (by positivity)).trans_eq (by ring)

theorem jadNSeven_product {ι : Type*} (s : Finset ι) (m : ι → ℕ)
    (x y : ι → K) (M D : ℝ) (hm : 0 < M) (hd : 0 ≤ D)
    (hx : ∀ i, ‖x i‖ ≤ M) (hy : ∀ i, ‖y i‖ ≤ M)
    (hxy : ∀ i, ‖x i - y i‖ ≤ D) :
    ‖(∏ i ∈ s, x i ^ m i) - ∏ i ∈ s, y i ^ m i‖ * M ≤
      M ^ (∑ i ∈ s, m i) * D := by
  classical
  have single (i : ι) (k : ℕ) :
      ‖x i ^ k - y i ^ k‖ * M ≤ M ^ k * D := by
    induction k with
    | zero => simp [hd]
    | succ k ih =>
      rw [pow_succ, pow_succ (y i)]
      refine jad_mul (i := k) (j := 1) hm hd ?_ ?_ ih ?_
      · rw [norm_pow]; exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _
      · simpa using hy i
      · rw [pow_one, mul_comm M D]
        exact mul_le_mul_of_nonneg_right (hxy i) hm.le
  have prodY (t : Finset ι) :
      ‖∏ i ∈ t, y i ^ m i‖ ≤ M ^ (∑ i ∈ t, m i) := by
    induction t using Finset.induction_on with
    | empty => simp
    | @insert i t hi ih =>
      rw [Finset.prod_insert hi, Finset.sum_insert hi, pow_add, norm_mul, norm_pow]
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (hy i) _) ih
        (norm_nonneg _) (pow_nonneg hm.le _)
  induction s using Finset.induction_on with
  | empty => simp [hd]
  | @insert i s hi ih =>
    rw [Finset.prod_insert hi, Finset.prod_insert hi, Finset.sum_insert hi]
    refine jad_mul hm hd ?_ (prodY s) (single i (m i)) ih
    rw [norm_pow]
    exact pow_le_pow_left₀ (norm_nonneg _) (hx i) _

theorem jadNSeven_monomial {n : ℕ}
    (m : Fin n → ℕ) (a : K) (x y : Fin n → K)
    (B r : ℝ) (hr : 0 < r) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r)
    (hd : 2 ≤ ∑ i, m i) (ha : ‖a‖ * r ^ (∑ i, m i) ≤ B) :
    ‖a * (∏ i, x i ^ m i) - a * (∏ i, y i ^ m i)‖ ≤
      B / r ^ 2 * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  by_cases h : x = y
  · simp [h]
  let M := max ‖x‖ ‖y‖
  have hm : 0 < M := by
    by_contra! hn
    have hx0 := norm_eq_zero.mp
      (le_antisymm ((le_max_left _ _).trans hn) (norm_nonneg x))
    have hy0 := norm_eq_zero.mp
      (le_antisymm ((le_max_right _ _).trans hn) (norm_nonneg y))
    exact h (hx0.trans hy0.symm)
  have hp := jadNSeven_product Finset.univ m x y M ‖x - y‖ hm (norm_nonneg _)
    (fun j => (norm_le_pi_norm x j).trans (le_max_left _ _))
    (fun j => (norm_le_pi_norm y j).trans (le_max_right _ _))
    (fun j => by simpa using norm_le_pi_norm (x - y) j)
  obtain ⟨k, hk⟩ := Nat.exists_eq_add_of_le hd
  rw [hk] at hp ha
  have hc : ‖a‖ * M ^ k ≤ B / r ^ 2 := by
    apply (le_div_iff₀ (by positivity : 0 < r ^ 2)).2
    calc
      _ ≤ ‖a‖ * r ^ k * r ^ 2 :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
          (pow_le_pow_left₀ hm.le (max_le hx hy) _) (norm_nonneg _)) (sq_nonneg _)
      _ = ‖a‖ * r ^ (2 + k) := by rw [pow_add]; ring
      _ ≤ _ := ha
  rw [← mul_sub, norm_mul]
  apply le_of_mul_le_mul_right _ hm
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left hp (norm_nonneg a)).trans ?_
  change ‖a‖ * (M ^ (2 + k) * ‖x - y‖) ≤ B / r ^ 2 * M * ‖x - y‖ * M
  rw [pow_add]
  convert mul_le_mul_of_nonneg_right hc
    (mul_nonneg (sq_nonneg M) (norm_nonneg (x - y))) using 1 <;> ring

theorem jadNSeven_series {n : ℕ}
    (a : (Fin n → ℕ) → K) (f : (Fin n → K) → K)
    (B r : ℝ) (hB : 0 ≤ B) (hr : 0 < r)
    (ha : ∀ m, ‖a m‖ * r ^ (∑ i, m i) ≤ B)
    (hs : ∀ z, ‖z‖ ≤ r →
      HasSum (fun m : {m : Fin n → ℕ // 2 ≤ ∑ i, m i} =>
        a m.val * ∏ i, z i ^ m.val i) (f z))
    (x y : Fin n → K) (hx : ‖x‖ ≤ r) (hy : ‖y‖ ≤ r) :
    ‖f x - f y‖ ≤ B / r ^ 2 * max ‖x‖ ‖y‖ * ‖x - y‖ := by
  refine jacNSeven_local_series
    (fun (m : {m : Fin n → ℕ // 2 ≤ ∑ i, m i}) z =>
      a m.val * ∏ i, z i ^ m.val i)
    f (B / r ^ 2) r (by positivity) hs ?_ x y hx hy
  intro m u v hu hv
  exact jadNSeven_monomial m.val (a m.val) u v B r hr hu hv m.property (ha m.val)

end Q484.AddGauss
