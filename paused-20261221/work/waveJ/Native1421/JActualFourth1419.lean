import Mathlib
namespace Q484.Native1421

theorem fourth14Divide {G I : Type*} [CommGroup G] [Fintype I]
    (μ P : Subgroup G) (x t : I → G) (ht : ∀ i, t i ∈ P)
    (hx : ∀ n : I → ℤ, (∏ i, x i ^ n i) ∈ μ ⊔ P → n = 0) :
    ∀ n : I → ℤ, (∏ i, (x i / t i) ^ n i) ∈ μ → n = 0 := by
  intro n hn
  apply hx n
  have he : (∏ i, x i ^ n i) =
      (∏ i, (x i / t i) ^ n i) * (∏ i, t i ^ n i) := by
    rw [← Finset.prod_mul_distrib]
    simp only [← mul_zpow, div_mul_cancel]
  rw [he]
  apply (μ ⊔ P).mul_mem
  · exact (show μ ≤ μ ⊔ P from le_sup_left) hn
  · apply (show P ≤ μ ⊔ P from le_sup_right)
    exact P.prod_mem (fun i _ => P.zpow_mem (ht i) (n i))

theorem fourth19Multiple {I M : Type*} [AddCommGroup M]
    (P : I → M) (h : LinearIndependent ℤ P) (m : ℕ) (hm : 0 < m) :
    LinearIndependent ℤ (fun i => m • P i) := by
  rw [linearIndependent_iff'] at h ⊢
  intro s g hg i hi
  have hsum : ∑ j ∈ s, (g j * (m : ℤ)) • P j = 0 := by
    simpa only [mul_smul, natCast_zsmul] using hg
  have hzero := h s (fun j => g j * (m : ℤ)) hsum i hi
  exact (mul_eq_zero.mp hzero).resolve_right (by exact_mod_cast hm.ne')

theorem fourth19Joint {I M : Type*} [AddCommGroup M]
    (P : I → M) (h : LinearIndependent ℤ P)
    (k n₀ : ℕ) (hk : 0 < k) (hn₀ : 0 < n₀) :
    ∃ m : ℕ, 0 < m ∧ k ∣ m ∧ n₀ ∣ m ∧
      LinearIndependent ℤ (fun i => m • P i) :=
  ⟨k*n₀, Nat.mul_pos hk hn₀, dvd_mul_right k n₀, dvd_mul_left n₀ k,
    fourth19Multiple P h _ (Nat.mul_pos hk hn₀)⟩
end Q484.Native1421
