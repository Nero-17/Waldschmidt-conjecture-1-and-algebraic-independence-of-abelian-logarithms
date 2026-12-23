import JMapBridgeN6FrameCurvatureScale

namespace Q484.PackSeven
open scoped InnerProductSpace ComplexConjugate

/- N6Kodaira, TeX 854. In the polarization step take L to be the actual
   unit-power Levi quadratic form and w the geometric orthonormal frame.
   Supply hw from the frame and hL from the full normalization at every
   vector, not merely a lower bound. Identify the commutator coefficients
   with the polarized entries and their M-fold scaling before using the
   last conclusion at n6CreationJet.dom. These geometric identifications
   and the choice of c remain to be supplied in the original declaration. -/
theorem n6FrameUnitDirections {V ι : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [Fintype ι] [DecidableEq ι]
    (w : ι → V) (hw : Orthonormal ℂ w) (L : V → ℝ) (c : ℝ)
    (hL : ∀ v, L v = c * ‖v‖^2) :
    let G := fun j i : ι => if j = i then c else 0
    (∀ j i, L (w j + w i) - L (w j) - L (w i) = if j = i then 2*c else 0) ∧
    (∀ j i, L (Complex.I • w j + w i) - L (w j) - L (w i) = 0) ∧
    (∀ i, c + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i) ∧
    (∀ M : ℕ, let H := fun j i => (M : ℝ) * G j i;
      ∀ i, c * (M : ℝ) + ∑ j ∈ Finset.univ.erase i, |H j i| ≤ H i i) := by
  intro G
  have cols : ∀ i, c + ∑ j ∈ Finset.univ.erase i, |G j i| ≤ G i i := by
    intro i
    have zero : ∑ j ∈ Finset.univ.erase i, |G j i| = 0 := by
      refine Finset.sum_eq_zero fun j hj => ?_
      simp [G, (Finset.mem_erase.mp hj).1]
    rw [zero,add_zero]
    simp [G]
  refine ⟨?_,?_,cols,n6FrameCurvatureScale G c cols⟩
  · intro j i
    rw [hL, hL, hL, norm_add_sq (𝕜 := ℂ), orthonormal_iff_ite.mp hw j i]
    by_cases h : j = i <;> simp [h] <;> ring
  · intro j i
    have im : RCLike.re ⟪Complex.I • w j,w i⟫_ℂ = 0 := by
      rw [inner_smul_left, orthonormal_iff_ite.mp hw j i]
      change (conj Complex.I * (if j = i then (1:ℂ) else 0)).re = 0
      split <;> simp
    rw [hL, hL, hL, norm_add_sq (𝕜 := ℂ), im, norm_smul, Complex.norm_I]
    ring

#print axioms n6FrameUnitDirections
end Q484.PackSeven
