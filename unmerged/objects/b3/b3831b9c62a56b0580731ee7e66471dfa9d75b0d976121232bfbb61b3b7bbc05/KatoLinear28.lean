import Mathlib

namespace Q484.Signed

variable {p : ℕ} [Fact p.Prime] {M N : Type*}
  [AddCommGroup M] [AddCommGroup N] [Module ℤ_[p] M] [Module ℤ_[p] N]

/-- Reduction of a scalar modulo each power of p makes its commutator
with an additive map divisible by that power in the target. -/
noncomputable def katoLinear28 (f : M →+ N)
    (sep : ∀ x : N, (∀ n : ℕ, ∃ y : N, (p ^ n : ℕ) • y = x) → x = 0) :
    M →ₗ[ℤ_[p]] N where
  toAddHom := f.toAddHom
  map_smul' := by
    intro a x
    change f (a • x) = a • f x
    apply sub_eq_zero.mp
    apply sep
    intro n
    obtain ⟨k,hk⟩ := PadicInt.exists_mem_span_pow a n
    obtain ⟨b,hb⟩ := Ideal.mem_span_singleton.mp hk
    have ha : a = (p : ℤ_[p]) ^ n * b + (k : ℤ_[p]) := sub_eq_iff_eq_add.mp hb
    refine ⟨f (b • x) - b • f x, ?_⟩
    rw [ha, ← Nat.cast_pow]
    simp only [add_smul, mul_smul, Nat.cast_smul_eq_nsmul, map_add, map_nsmul,
      smul_sub, add_sub_add_right_eq_sub]

@[simp] theorem katoLinear28_apply (f : M →+ N)
    (sep : ∀ x : N, (∀ n : ℕ, ∃ y : N, (p ^ n : ℕ) • y = x) → x = 0) (x : M) :
    katoLinear28 (p := p) f sep x = f x := rfl

#print axioms katoLinear28
end Q484.Signed
