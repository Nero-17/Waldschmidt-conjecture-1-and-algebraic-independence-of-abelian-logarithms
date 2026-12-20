import Mathlib
namespace Q484.Height
variable {p : ℕ} [Fact p.Prime] {T Y : Type} [AddCommGroup T] [Module ℤ_[p] T]
    [AddCommGroup Y] [Module ℤ_[p] Y]

def rankFineTorsion (j : T →+ Y) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0) :
    T →ₗ[ℤ_[p]] Y where
  toFun := j
  map_add' := j.map_add
  map_smul' := by
    intro a t
    obtain ⟨n, hn⟩ := primary t
    obtain ⟨b, hb⟩ := Ideal.mem_span_singleton.mp (PadicInt.appr_spec n a)
    have approx {Z : Type} [AddCommGroup Z] [Module ℤ_[p] Z] (x : Z) (hx : p^n • x = 0) :
        a • x = a.appr n • x := by
      rw [← Nat.cast_smul_eq_nsmul ℤ_[p], ← sub_eq_zero, ← sub_smul, hb,
        mul_comm, mul_smul, ← Nat.cast_pow, Nat.cast_smul_eq_nsmul, hx, smul_zero]
    change j (a • t) = a • j t
    rw [approx t hn, approx (j t) (by rw [← map_nsmul, hn, map_zero]), map_nsmul]

@[simp] theorem rankFineTorsion_apply (j : T →+ Y) (primary : ∀ t : T, ∃ b : ℕ, p ^ b • t = 0)
    (t : T) : rankFineTorsion j primary t = j t := rfl
#print axioms rankFineTorsion
end Q484.Height
