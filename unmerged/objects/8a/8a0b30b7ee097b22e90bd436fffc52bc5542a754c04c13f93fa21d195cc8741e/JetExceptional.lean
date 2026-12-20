import Q484.Curve.LocalOrder

namespace Q484.Curve

/-- Section 12, lines 4658–4661. At an actual double hit the weighted
criterion forces a unique deficient block, with both factors equal to one. -/
theorem double_hit_unique_block {ι K E : Type*} [Fintype ι] [Field K]
    [AddCommGroup E] [Module K E] {V : Submodule K E} {c : ℕ → E}
    (r a s : ι → ℕ) (hs : ∀ j, r j < a j → 0 < s j)
    (i : ι) (hi : r i < a i)
    (simple : 2 ≤ ∑ j, s j * (a j - r j) → ExactIntegralOrder V c 1)
    (double : ExactIntegralOrder V c 2) :
    s i = 1 ∧ a i = r i + 1 ∧ ∀ j, r j < a j → j = i := by
  classical
  have bound : (∑ j, s j * (a j - r j)) ≤ 1 := by
    by_contra! h
    exact (simple (by omega)).2 double.1
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)] at bound
  have pos := hs i hi
  have left := Nat.mul_le_mul_left (s i) (show 1 ≤ a i - r i by omega)
  have right := Nat.mul_le_mul_right (a i - r i) (show 1 ≤ s i by omega)
  simp only [mul_one, one_mul] at left right
  refine ⟨by omega, by omega, ?_⟩
  intro j hj
  by_contra hji
  have lower : s j * (a j - r j) ≤
      ∑ k ∈ Finset.univ.erase i, s k * (a k - r k) :=
    Finset.single_le_sum (f := fun k => s k * (a k - r k))
      (fun _ _ => Nat.zero_le _) (Finset.mem_erase.mpr ⟨hji, Finset.mem_univ j⟩)
  have positive := Nat.mul_pos (hs j hj) (Nat.sub_pos_of_lt hj)
  omega

end Q484.Curve
