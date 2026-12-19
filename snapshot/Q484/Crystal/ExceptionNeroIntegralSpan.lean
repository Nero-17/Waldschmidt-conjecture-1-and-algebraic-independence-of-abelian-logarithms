import Mathlib

namespace Q484.Crystal

theorem exceptionNeroIntegralSpan {S D ι : Type*} [AddCommGroup S]
    [AddCommGroup D] [Module ℚ D] (i : S →+ D) (b : ι → S)
    (h : Submodule.span ℚ (Set.range (fun j => i (b j))) = ⊤) (s : S) :
    ∃ n : ℕ, n ≠ 0 ∧ ∃ t ∈ Submodule.span ℤ (Set.range b), i t = n • i s := by
  have aux (x : D) (hx : x ∈ Submodule.span ℚ (Set.range (fun j => i (b j)))) :
      ∃ n : ℕ, n ≠ 0 ∧ ∃ t ∈ Submodule.span ℤ (Set.range b), i t = n • x := by
    induction hx using Submodule.span_induction with
    | mem x hx =>
      obtain ⟨j, rfl⟩ := hx
      exact ⟨1, one_ne_zero, b j, Submodule.subset_span ⟨j, rfl⟩, (one_smul ℕ _).symm⟩
    | zero => exact ⟨1, one_ne_zero, 0, Submodule.zero_mem _, by simp⟩
    | add x y _ _ ix iy =>
      obtain ⟨n, hn, t, ht, et⟩ := ix
      obtain ⟨m, hm, u, hu, eu⟩ := iy
      refine ⟨n * m, mul_ne_zero hn hm, m • t + n • u, ?_, ?_⟩
      · rw [← Nat.cast_smul_eq_nsmul ℤ m, ← Nat.cast_smul_eq_nsmul ℤ n]
        exact Submodule.add_mem _ (Submodule.smul_mem _ _ ht) (Submodule.smul_mem _ _ hu)
      rw [map_add, map_nsmul, map_nsmul, et, eu, ← mul_smul, ← mul_smul,
        Nat.mul_comm m n, smul_add]
    | smul q x _ ix =>
      obtain ⟨n, hn, t, ht, et⟩ := ix
      refine ⟨n * q.den, mul_ne_zero hn q.den_ne_zero, q.num • t,
        Submodule.smul_mem _ _ ht, ?_⟩
      have he : (q.den : ℚ) * q = (q.num : ℚ) := by
        rw [mul_comm]
        exact (eq_div_iff (by exact_mod_cast q.den_ne_zero : (q.den : ℚ) ≠ 0)).mp
          (Rat.num_div_den q).symm
      rw [map_zsmul, et, mul_smul, smul_comm q.num n,
        ← Int.cast_smul_eq_zsmul ℚ, ← Nat.cast_smul_eq_nsmul ℚ q.den, ← mul_smul, he]
  exact aux (i s) (by rw [h]; exact Submodule.mem_top)

#print axioms exceptionNeroIntegralSpan

end Q484.Crystal
