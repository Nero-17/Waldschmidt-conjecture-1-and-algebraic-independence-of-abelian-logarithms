import Mathlib
open Filter Topology
namespace Q484.JointCrystal
variable {K : Type*} [NormedField K]

theorem cm_nat_bound (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (n : ℕ) : ‖(n : K)‖ ≤ 1 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.cast_succ]
    exact (hu _ _).trans (max_le ih (le_of_eq norm_one))

theorem cm_coprime_norm (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    {p N : ℕ} (hp : ‖(p : K)‖ < 1) (hc : p.Coprime N) :
    ‖(N : K)‖ = 1 := by
  apply le_antisymm (cm_nat_bound hu N)
  by_contra! hN
  have hz (a : ℤ) : ‖(a : K)‖ ≤ 1 := by
    cases a with
    | ofNat n => simpa using cm_nat_bound hu n
    | negSucc n => simpa only [Int.cast_negSucc, norm_neg, Nat.cast_succ] using cm_nat_bound hu (n+1)
  have bezout : (1 : K) = (p : K) * (Nat.gcdA p N : K) +
        (N : K) * (Nat.gcdB p N : K) := by
    have h := congrArg (fun a : ℤ => (a : K)) (Nat.gcd_eq_gcd_ab p N)
    change Nat.gcd p N = 1 at hc
    simpa [hc] using h
  have small (n : ℕ) (a : ℤ) (hn : ‖(n : K)‖ < 1) :
      ‖(n : K) * (a : K)‖ < 1 := by
    rw [norm_mul]
    exact (mul_le_of_le_one_right (norm_nonneg _) (hz a)).trans_lt hn
  have h := (hu ((p : K) * (Nat.gcdA p N : K))
      ((N : K) * (Nat.gcdB p N : K))).trans_lt
    (max_lt (small p _ hp) (small N _ hN))
  rw [← bezout, norm_one] at h
  exact lt_irrefl _ h

theorem cm_uniform_marked_disk {I : Type*}
    (hu : ∀ x y : K, ‖x+y‖ ≤ max ‖x‖ ‖y‖)
    (p m : ℕ) (hp : ‖(p : K)‖ < 1) (hp0 : 0 < p) (hm : 0 < m)
    (s : Finset I) (l : I → K) (r : I → ℝ) (hr : ∀ i ∈ s, 0 < r i) :
    ∃ n₀ : ℕ, 0 < n₀ ∧ m ∣ n₀ ∧ (∃ k : ℕ, n₀ = m*p^k) ∧
      ∀ (N a : ℕ), p.Coprime N → ∀ i ∈ s,
        ‖(n₀ : K) * ((a : K) / (N : K)) * l i‖ < r i := by
  have hpow : Tendsto (fun n : ℕ => (p : K)^n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one hp
  have hall : ∀ᶠ n : ℕ in atTop, ∀ i ∈ s, ‖(m : K) * (p : K)^n * l i‖ < r i := by
    apply (Filter.eventually_all_finset s).mpr
    intro i hi
    have lim : Tendsto (fun n : ℕ => ‖(m : K) * (p : K)^n * l i‖) atTop (𝓝 0) := by
      simpa using ((hpow.const_mul (m : K)).mul_const (l i)).norm
    exact lim.eventually (gt_mem_nhds (hr i hi))
  obtain ⟨k,hk⟩ := hall.exists
  refine ⟨m*p^k, Nat.mul_pos hm (pow_pos hp0 k), dvd_mul_right _ _, ⟨k,rfl⟩, ?_⟩
  intro N a hc i hi
  rw [Nat.cast_mul, Nat.cast_pow, mul_right_comm _ _ (l i), norm_mul,
    norm_div, cm_coprime_norm hu hp hc, div_one]
  exact (mul_le_of_le_one_right (norm_nonneg _) (cm_nat_bound hu a)).trans_lt (hk i hi)
end Q484.JointCrystal

