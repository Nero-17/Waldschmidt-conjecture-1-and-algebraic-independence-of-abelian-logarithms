import Q484.CrystalFull.Deuring72TraceIrred

namespace Q484.Crystal

theorem deuring72_trace_minimal {R : Type*} [Ring R] [CharZero R]
    (dual : R →+ R) (fixInt : ∀ m : ℤ, dual (m : R) = (m : R))
    (deg : R → ℤ) (norm : ∀ f : R, f * dual f = (deg f : R))
    (trace : ∀ f : R, ∃ t : ℤ, f + dual f = (t : R))
    (pos : ∀ f, f ≠ 0 → 0 < deg f)
    (p : ℕ) (hp : 1 < p)
    (divide : ∀ f : R, ∃ (m : ℤ) (b : R), f = (m : R) + (p : R) * b) :
    ∀ f : R, ∃ m : ℤ, f = (m : R) := by
  classical
  have positive (f : R) (hf : ∀ m : ℤ, f ≠ (m : R)) : 0 < deg (f - dual f) := by
    obtain ⟨t,ht⟩ := trace f
    apply pos
    intro he
    apply deuring72_nonscalar dual fixInt deg norm f t ht pos hf
    rw [two_mul, ← ht, ← sub_eq_zero.mp he]
  intro f
  by_contra! hf
  have ex : ∃ n : ℕ, ∃ a : R, (∀ m : ℤ, a ≠ (m : R)) ∧
      (deg (a - dual a)).toNat = n := ⟨_,f,hf,rfl⟩
  obtain ⟨a,ha,ea⟩ := Nat.find_spec ex
  obtain ⟨m,b,hb⟩ := divide a
  have nb : ∀ j : ℤ, b ≠ (j : R) := by
    intro j e
    apply ha (m + (p : ℤ)*j)
    rw [hb,e]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_natCast]
  have ha' := positive a ha
  have hb' := positive b nb
  have skew : a - dual a = ((p : ℤ) : R) * (b - dual b) := by
    have hd : dual ((p : R) * b) = (p : R) * dual b := by
      rw [← nsmul_eq_mul, map_nsmul, nsmul_eq_mul]
    rw [hb, map_add, fixInt, hd, Int.cast_natCast, mul_sub]
    abel
  obtain ⟨t,ht⟩ := trace (b - dual b)
  have scale := deuring72_degree dual fixInt deg norm (b - dual b) t ht (p : ℤ) 0
  simp only [Int.cast_zero, add_zero, mul_zero, zero_mul, zero_pow (by decide : 2 ≠ 0)] at scale
  have big : 1 < (p : ℤ)^2 := by
    have h : 1 < (p : ℤ) := by exact_mod_cast hp
    nlinarith
  have lt : deg (b - dual b) < deg (a - dual a) := by
    rw [skew, scale]
    exact lt_mul_of_one_lt_left hb' big
  exact Nat.find_min ex (show (deg (b - dual b)).toNat < Nat.find ex by omega) ⟨b,nb,rfl⟩

end Q484.Crystal
