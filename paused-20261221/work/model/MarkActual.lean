import Mathlib

namespace Q484.JointCrystal

/-- At the marking x = 1 in the first block of (heis), scaling the
simultaneous translations by the fixed positive multiplier is invertible. -/
theorem cm_marking_bijective (I : Type*) (n₀ : ℕ) (hn : 0 < n₀) :
    ∀ᶠ l : Nat.Primes in Filter.cofinite,
      Function.Bijective (fun u : I → ZMod l.val × ZMod l.val => n₀ • u) := by
  have hlarge : ∀ᶠ l : Nat.Primes in Filter.cofinite, n₀ < l.val := by
    change Set.Finite {l : Nat.Primes | ¬ n₀ < l.val}
    have hi : Function.Injective (fun l : Nat.Primes => l.val) :=
      fun _ _ h => Subtype.ext h
    exact ((Set.finite_Iic n₀).preimage (hi.injOn)).subset (fun _ h => le_of_not_gt h)
  filter_upwards [hlarge] with l hl
  letI : Fact l.val.Prime := ⟨l.property⟩
  have hne : (n₀ : ZMod l.val) ≠ 0 := by
    intro h
    exact (not_le_of_gt hl) (Nat.le_of_dvd hn ((ZMod.natCast_eq_zero_iff n₀ l.val).mp h))
  have he : (fun u : I → ZMod l.val × ZMod l.val => n₀ • u) =
      (fun u => (n₀ : ZMod l.val) • u) := by
    funext u
    change n₀ • u = (n₀ : ZMod l.val) • u
    rw [Nat.cast_smul_eq_nsmul]
  rw [he]
  let g := fun u : I → ZMod l.val × ZMod l.val => (n₀ : ZMod l.val)⁻¹ • u
  have hleft : Function.LeftInverse g (fun u => (n₀ : ZMod l.val) • u) := by
    intro u
    simp only [g, smul_smul, inv_mul_cancel₀ hne, one_smul]
  have hright : Function.RightInverse g (fun u => (n₀ : ZMod l.val) • u) := by
    intro u
    simp only [g, smul_smul, mul_inv_cancel₀ hne, one_smul]
  exact ⟨hleft.injective, hright.surjective⟩

end Q484.JointCrystal
