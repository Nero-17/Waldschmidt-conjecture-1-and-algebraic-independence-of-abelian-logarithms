import JTTreeKernel

namespace Q484.Curve

variable {V Z : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup Z]

theorem half_period_eq_iff (q : V →+ Z) (x y : q.ker) :
    q ((2 : ℚ)⁻¹ • x.val) = q ((2 : ℚ)⁻¹ • y.val) ↔
      ∃ t : q.ker, x - y = (2 : ℤ) • t := by
  rw [← sub_eq_zero, ← map_sub, ← smul_sub]
  constructor
  · intro h
    refine ⟨⟨_, h⟩, Subtype.ext ?_⟩
    change x.val - y.val = (2 : ℤ) • ((2 : ℚ)⁻¹ • (x.val - y.val))
    rw [two_zsmul, ← two_smul ℚ, smul_smul,
      mul_inv_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul]
  · rintro ⟨t, ht⟩
    have e : x.val - y.val = (2 : ℤ) • t.val := congrArg Subtype.val ht
    rw [e, two_zsmul, ← two_smul ℚ, smul_smul,
      inv_mul_cancel₀ (by norm_num : (2 : ℚ) ≠ 0), one_smul]
    exact t.property

theorem basis_half_period_injective {ι : Type*} (q : V →+ Z)
    (basis : Module.Basis ι ℤ q.ker) :
    Function.Injective (fun i => q ((2 : ℚ)⁻¹ • (basis i).val)) := by
  classical
  intro i j h
  obtain ⟨t, ht⟩ := (half_period_eq_iff q (basis i) (basis j)).mp h
  by_contra hij
  have e := congrArg (basis.coord i) ht
  rw [map_sub, two_zsmul, map_add] at e
  simp [hij, Ne.symm hij] at e
  omega

end Q484.Curve
