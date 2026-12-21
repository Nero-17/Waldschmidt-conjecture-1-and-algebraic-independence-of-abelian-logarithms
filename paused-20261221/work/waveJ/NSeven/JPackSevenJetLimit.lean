import JPackSevenCubeCut
open Filter Topology
namespace Q484.PackSeven

theorem box_cutoff_limit {d L : ℕ} (F : (Fin d → ℤ) → ℂ)
    (hs : Summable (fun n => ‖∑ u ∈ integerShell d L n, F u‖))
    (q : ℕ) (hb : ‖∑' n, ∑ u ∈ integerShell d L n, F u‖ ≤ (1/2 : ℝ)^q) :
    ∃ S : ℂ, Tendsto (fun n : ℕ => ∑ u ∈ integerBox d (2^n * L), F u) atTop (𝓝 S) ∧
      ‖S - ∑ u ∈ integerBox d L, F u‖ ≤ (1/2 : ℝ)^q := by
  have hmono (n : ℕ) : integerBox d (2^n * L) ⊆ integerBox d (2^(n+1) * L) := by
    intro u hu
    apply mem_box.mpr
    intro i
    have hm : 2^n * L ≤ 2^(n+1) * L :=
      Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (Nat.le_succ n))
    exact ((mem_box.mp hu) i).trans (by exact_mod_cast hm)
  have he (n : ℕ) : (∑ u ∈ integerShell d L n, F u) =
      (∑ u ∈ integerBox d (2^(n+1) * L), F u) - ∑ u ∈ integerBox d (2^n * L), F u :=
    eq_sub_of_add_eq (Finset.sum_sdiff (hmono n))
  have hpart (N : ℕ) : (∑ n ∈ Finset.range N, ∑ u ∈ integerShell d L n, F u) =
      (∑ u ∈ integerBox d (2^N * L), F u) - ∑ u ∈ integerBox d L, F u := by
    simp_rw [he]
    simpa only [pow_zero, one_mul] using
      (Finset.sum_range_sub (fun n => ∑ u ∈ integerBox d (2^n * L), F u) N)
  have ht := hs.of_norm.hasSum.tendsto_sum_nat.add_const (∑ u ∈ integerBox d L, F u)
  refine ⟨(∑' n, ∑ u ∈ integerShell d L n, F u) + ∑ u ∈ integerBox d L, F u, ?_, ?_⟩
  · simpa only [hpart, sub_add_cancel] using ht
  · rwa [add_sub_cancel_right]

theorem jet_weight {d k J n L : ℕ} (D : ℝ) (hD : 1 ≤ D) (hL : 1 ≤ L) (hk : k ≤ J)
    (u : Fin d → ℤ) (hu : u ∈ integerShell d L n) (i : Fin k → Fin d)
    (lam : Fin k → (Fin d → ℤ) → ℂ)
    (hlam : ∀ a, ‖lam a u‖ ≤ D * |(u (i a) : ℝ)|) :
    ‖∏ a, lam a u‖ ≤ (D * ((2 : ℝ) ^ (n + 1) * (L : ℝ))) ^ J := by
  have hout : u ∈ integerBox d (2 ^ (n+1)*L) := (Finset.mem_sdiff.mp hu).1
  have hcoord (a : Fin k) : |(u (i a) : ℝ)| ≤ (2 : ℝ)^(n+1) * L := by
    exact_mod_cast (mem_box.mp hout) (i a)
  have hbase : 1 ≤ D * ((2 : ℝ)^(n+1) * L) :=
    one_le_mul_of_one_le_of_one_le hD (one_le_mul_of_one_le_of_one_le
      (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)) (by exact_mod_cast hL))
  rw [norm_prod]
  calc
    _ ≤ ∏ _a : Fin k, D * ((2 : ℝ)^(n+1)*L) := by
      suffices h : ∀ s : Finset (Fin k), (∏ a ∈ s, ‖lam a u‖) ≤
          ∏ _a ∈ s, D * ((2 : ℝ)^(n+1)*L) from h Finset.univ
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.prod_insert ha, Finset.prod_insert ha]
        exact mul_le_mul ((hlam a).trans (mul_le_mul_of_nonneg_left (hcoord a)
          (zero_le_one.trans hD))) ih (Finset.prod_nonneg (fun _ _ => norm_nonneg _))
          (zero_le_one.trans hbase)
    _ = (D * ((2 : ℝ)^(n+1)*L))^k := by
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin]
    _ ≤ _ := pow_le_pow_right₀ hbase hk

end Q484.PackSeven
