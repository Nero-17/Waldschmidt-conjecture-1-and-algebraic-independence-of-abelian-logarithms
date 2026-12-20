import Q484.Height.Lattice
import Q484.Unnumbered20.ShortZero

namespace Q484.Height

theorem actual_regulator_unit_image {p : ℕ} [Fact p.Prime]
    {L : Type} [Field L] [Algebra ℚ_[p] L]
    {I : Type} [Fintype I] [DecidableEq I] (B : Matrix I I ℚ_[p]) :
    ∃ (q : ℚ) (u : ℤ_[p]ˣ),
      (B.map (algebraMap ℚ_[p] L)).det =
        algebraMap ℚ_[p] L (((u : ℤ_[p]) : ℚ_[p]) * q) := by
  obtain ⟨q, u, hu⟩ := padic_unit_class_rational B.det
  refine ⟨q, u, ?_⟩
  rw [← hu, RingHom.map_det]
  rfl

#print axioms actual_regulator_unit_image
end Q484.Height
