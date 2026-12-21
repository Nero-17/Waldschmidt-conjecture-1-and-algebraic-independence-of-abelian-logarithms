import Mathlib

namespace Q484.Signed
open scoped TensorProduct nonZeroDivisors

set_option maxHeartbeats 1500000
theorem katoTensorLocate28 {p : ℕ} [Fact p.Prime]
    {D H : Type*} [AddCommGroup D] [AddCommGroup H]
    [Module ℤ_[p] D] [Module ℤ_[p] H] [Module ℚ_[p] H]
    [Module (PowerSeries ℤ_[p]) D] [Module (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) D]
    [IsScalarTower ℤ_[p] (PowerSeries ℤ_[p]) H]
    [IsScalarTower ℤ_[p] ℚ_[p] H]
    (f : D →ₗ[PowerSeries ℤ_[p]] H)
    [IsLocalizedModule (Submonoid.powers (p : PowerSeries ℤ_[p])) f] :
    ∃ e : (ℚ_[p] ⊗[ℤ_[p]] D) ≃ₗ[ℚ_[p]] H,
      ∀ x, e ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] x) = f x := by
  have nz (n : ℕ) : (p : ℤ_[p]) ^ n ∈ (ℤ_[p])⁰ :=
    mem_nonZeroDivisors_iff_ne_zero.mpr
      (pow_ne_zero _ (Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero))
  have hi : IsLocalizedModule (ℤ_[p])⁰ (LinearMap.id : H →ₗ[ℤ_[p]] H) :=
    isLocalizedModule_id (ℤ_[p])⁰ H ℚ_[p]
  have hf : IsLocalizedModule (ℤ_[p])⁰ (f.restrictScalars ℤ_[p]) := by
    refine ⟨hi.map_units, ?_, ?_⟩
    · intro y
      obtain ⟨⟨x, _, n, rfl⟩, h⟩ :=
        IsLocalizedModule.surj (.powers (p : PowerSeries ℤ_[p])) f y
      refine ⟨⟨x, ⟨_, nz n⟩⟩, ?_⟩
      change (p : PowerSeries ℤ_[p]) ^ n • y = f x at h
      change (p : ℤ_[p]) ^ n • y = f x
      rw [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at h ⊢
      exact h
    · intro x y h
      obtain ⟨⟨_, n, rfl⟩, he⟩ :=
        (IsLocalizedModule.eq_iff_exists (.powers (p : PowerSeries ℤ_[p])) f
          (x₁ := x) (x₂ := y)).mp h
      refine ⟨⟨_, nz n⟩, ?_⟩
      change (p : PowerSeries ℤ_[p]) ^ n • x = (p : PowerSeries ℤ_[p]) ^ n • y at he
      change (p : ℤ_[p]) ^ n • x = (p : ℤ_[p]) ^ n • y
      simp only [← Nat.cast_pow, Nat.cast_smul_eq_nsmul] at he ⊢
      exact he
  have h := IsLocalizedModule.isBaseChange (ℤ_[p])⁰ ℚ_[p] (f.restrictScalars ℤ_[p])
  refine ⟨h.equiv, fun x => ?_⟩
  rw [IsBaseChange.equiv_tmul, one_smul]
  rfl

#print axioms katoTensorLocate28
end Q484.Signed
