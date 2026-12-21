import Q484.Height.WeierstrassAdele

namespace Q484.JointCrystal

theorem cm_exp_division_levels {F V G : Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [AddCommGroup G]
    (exp : V →+ G) (mark : V) (l : Nat.Primes) (k : ℕ) :
    l.val • exp (((l.val : F) ^ (k + 1))⁻¹ • mark) =
      exp (((l.val : F) ^ k)⁻¹ • mark) := by
  have hl : (l.val : F) ≠ 0 := Nat.cast_ne_zero.mpr l.property.ne_zero
  rw [← map_nsmul, ← Nat.cast_smul_eq_nsmul F, smul_smul,
    pow_succ, mul_inv_rev, ← mul_assoc, mul_inv_cancel₀ hl, one_mul]

theorem cm_exp_division_tower {F V G I : Type*} [Field F] [CharZero F]
    [AddCommGroup V] [Module F V] [AddCommGroup G]
    (exp : V →+ G) (mark : I → V) (P : I → G)
    (hmark : ∀ i, exp (mark i) = P i) :
    ∃ tower : Nat.Primes → ℕ → I → G,
      (∀ l j, l.val • tower l 0 j = P j) ∧
      (∀ l k i, l.val • tower l (k+1) i = tower l k i) ∧
      ∀ l k i, tower l k i = exp (((l.val : F) ^ (k+1))⁻¹ • mark i) := by
  refine ⟨fun l k i => exp (((l.val : F) ^ (k+1))⁻¹ • mark i), ?_, ?_, by intros; rfl⟩
  · intro l j
    simpa only [pow_zero, inv_one, one_smul, hmark] using
      cm_exp_division_levels (F := F) exp (mark j) l 0
  · intro l k i
    exact cm_exp_division_levels (F := F) exp (mark i) l (k+1)

end Q484.JointCrystal
