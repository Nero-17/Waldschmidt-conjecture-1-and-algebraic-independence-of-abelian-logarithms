import Q484.Curve.SectionTwelveDivisorGenerationN7

namespace Q484.Curve

/-- A degree-one pencil forces genus zero. For a special divisor use
Clifford, and in the nonspecial case use the exact Riemann–Roch formula. -/
theorem ajDegreeOne23 (genus sections residual : ℕ)
    (pencil : 2 ≤ sections)
    (rr : sections + genus = 2 + residual)
    (clifford : 0 < residual → 2 * sections ≤ 3) : genus = 0 := by
  by_cases h : 0 < residual
  · have := clifford h
    omega
  · omega

/-- Pointwise injectivity, applicable over any field where the displayed
divisor-class and linear-system data have been established. -/
theorem ajPoint23 {X J K : Type*} [AddCommGroup J]
    (o : X) (cl : (X →₀ ℤ) →+ J) (div : K → X →₀ ℤ)
    (principal : ∀ x y, cl (Finsupp.single x 1 - Finsupp.single y 1) = 0 →
      ∃ u, div u = Finsupp.single x 1 - Finsupp.single y 1)
    (genus : ℕ) (positive : 0 < genus)
    (sections residual : X → ℕ)
    (rr : ∀ y, sections y + genus = 2 + residual y)
    (clifford : ∀ y, 0 < residual y → 2 * sections y ≤ 3)
    (pencil : ∀ y u, div u ≠ 0 →
      (∀ z, 0 ≤ div u z + Finsupp.single y (1 : ℤ) z) → 2 ≤ sections y) :
    Function.Injective (fun x => cl (Finsupp.single x 1 - Finsupp.single o 1)) := by
  classical
  intro x y h
  change cl (Finsupp.single x 1 - Finsupp.single o 1) =
    cl (Finsupp.single y 1 - Finsupp.single o 1) at h
  simp only [map_sub, sub_left_inj] at h
  obtain ⟨u, hu⟩ := principal x y
    (by rw [map_sub, h, sub_self])
  by_contra ne
  have nz : div u ≠ 0 := by
    intro hz
    have hx := DFunLike.congr_fun (hu.symm.trans hz) x
    simp [Finsupp.single_apply, ne, Ne.symm ne] at hx
  have hp := pencil y u nz (by
    intro z
    rw [hu, Finsupp.sub_apply, sub_add_cancel]
    simp only [Finsupp.single_apply]
    split <;> norm_num)
  exact (Nat.ne_of_gt positive) (ajDegreeOne23 genus _ _ hp (rr y) (clifford y))

#print axioms ajDegreeOne23
#print axioms ajPoint23
end Q484.Curve
