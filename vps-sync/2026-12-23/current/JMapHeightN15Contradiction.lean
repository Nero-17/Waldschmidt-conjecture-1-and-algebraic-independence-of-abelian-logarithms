import Mathlib

namespace Q484.Quant

theorem n15RatioPrecision {F : Type*} [NormedField F] (value pivot : F)
    (P loss : ℝ) (hval : ‖value‖ ≤ Real.exp (-(40 * P * Real.log 2) - loss))
    (hpivot : ‖pivot‖⁻¹ ≤ Real.exp loss) :
    ‖value / pivot‖ ≤ (2 : ℝ) ^ (-(40 * P)) := by
  rw [norm_div, div_eq_mul_inv]
  refine (mul_le_mul hval hpivot (by positivity) (Real.exp_pos _).le).trans ?_
  rw [← Real.exp_add, sub_add_cancel, Real.rpow_def_of_pos (by norm_num : (0:ℝ) < 2)]
  exact le_of_eq (congrArg Real.exp (by ring))

/-- The uniform comparison is applied to the same kernel and the same pivot
as the interpolation estimate. The covolume and precision margins are separate. -/
theorem n15Contradiction {F V J : Type} [NormedField F]
    [NormedAddCommGroup V] [NormedSpace ℂ V]
    (value pivot : F) (P loss : ℝ) (hP : 0 ≤ P)
    (hval : ‖value‖ ≤ Real.exp (-(40 * P * Real.log 2) - loss))
    (hpivot : ‖pivot‖⁻¹ ≤ Real.exp loss)
    (W : Submodule ℂ V) (Φ : V →L[ℂ] ℂ) (u : V) (δ : ℝ)
    (x : J → V) (ε : J → ℝ) (m : ℕ)
    (interp : ∃ z : J → V, ∀ j, z j ∈ W ⊓ LinearMap.ker Φ.toLinearMap ∧
      ‖z j - x j‖ ≤ ε j + ((‖Φ‖ * ε j) / δ) * ‖u‖)
    (herr : ∀ j, ε j + ((‖Φ‖ * ε j) / δ) * ‖u‖ ≤ (2 : ℝ) ^ (-(m : ℝ)^4))
    (covol : Submodule ℂ V → ℝ) (factor index : ℝ) (hf : 0 ≤ factor)
    (hc : covol (W ⊓ LinearMap.ker Φ.toLinearMap) ≤ ‖Φ‖ * covol W)
    (hb : factor * (‖Φ‖ * covol W) < index)
    (comparison : ‖value / pivot‖ ≤ (2 : ℝ) ^ (-(30 * P)) →
      (∃ z : J → V, ∀ j, z j ∈ W ⊓ LinearMap.ker Φ.toLinearMap ∧
        ‖z j - x j‖ ≤ (2 : ℝ) ^ (-(m : ℝ)^4)) →
      index ≤ factor * covol (W ⊓ LinearMap.ker Φ.toLinearMap)) : False := by
  have h40 := n15RatioPrecision value pivot P loss hval hpivot
  have h30 : ‖value / pivot‖ ≤ (2 : ℝ) ^ (-(30 * P)) :=
    h40.trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith))
  obtain ⟨z, hz⟩ := interp
  have lower := comparison h30 ⟨z, fun j => ⟨(hz j).1, (hz j).2.trans (herr j)⟩⟩
  exact (not_lt_of_ge (lower.trans (mul_le_mul_of_nonneg_left hc hf))) hb

end Q484.Quant
