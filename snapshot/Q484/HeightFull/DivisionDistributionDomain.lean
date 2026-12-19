import Mathlib

namespace Q484.Height
open Set

theorem compact_period_domain (Λ : ℤ × ℤ →+ ℂ)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1)) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + Λ a := by
  let F := fun p : ℝ × ℝ => (p.1 : ℂ) * Λ (1,0) + (p.2 : ℂ) * Λ (0,1)
  have hc : Continuous F := by unfold F; fun_prop
  let D := Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) 1
  refine ⟨F '' D,(isCompact_Icc.prod isCompact_Icc).image hc,?_⟩
  intro w
  obtain ⟨a,b,rfl⟩ := span w
  have m (x : ℝ) : x - ⌊x⌋ ∈ Icc (0:ℝ) 1 :=
    ⟨sub_nonneg.mpr (Int.floor_le x),sub_le_iff_le_add.mpr
      (by rw [add_comm]; exact (Int.lt_floor_add_one x).le)⟩
  refine ⟨F (a-⌊a⌋,b-⌊b⌋), ⟨_,⟨m a,m b⟩,rfl⟩,(⌊a⌋,⌊b⌋),?_⟩
  have eq : (⌊a⌋,⌊b⌋) = ⌊a⌋ • ((1,0) : ℤ × ℤ) + ⌊b⌋ • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  rw [eq,map_add,map_zsmul,map_zsmul]
  simp only [F,Complex.ofReal_sub,Complex.ofReal_intCast,zsmul_eq_mul]
  ring

end Q484.Height
