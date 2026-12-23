import Mathlib

namespace Q484.PackSeven

/- N6Kodaira: use n6WeakKernelSampleUniqueness in weak kernel interpolation
before identifying sections in n6WeakHarmonicJet. Substitute the actual
weak kernel Z, finite moment samples S and local energies F,G. Establish
cover, poincare, overlap and the strict product bound at the chosen scale.
The moment approximation and matching section still have to be constructed.
The shifted and first regularity inputs remain separate obligations. -/
theorem n6WeakKernelSampleUniqueness {U α : Type*} [NormedAddCommGroup U]
    [InnerProductSpace ℝ U] [Fintype α] {m : ℕ}
    (Z : Submodule ℝ U) (S : U →ₗ[ℝ] (Fin m → ℝ))
    (F G : α → U → ℝ) (a b : ℝ) (ha : 0 ≤ a) (_hb : 0 ≤ b) (hab : a * b < 1)
    (cover : ∀ z ∈ Z, S z = 0 → ‖z‖ ^ 2 ≤ ∑ i, F i z)
    (poincare : ∀ z ∈ Z, S z = 0 → ∀ i, F i z ≤ a * G i z)
    (overlap : ∀ z ∈ Z, S z = 0 → ∑ i, G i z ≤ b * ‖z‖ ^ 2) :
    Function.Injective (S.domRestrict Z) ∧
    ∀ x ∈ Z, ∀ y ∈ Z, S x = S y → x = y := by
  have trivialKernel (z : U) (hz : z ∈ Z) (hs : S z = 0) : z = 0 := by
    have bound : ‖z‖ ^ 2 ≤ a * b * ‖z‖ ^ 2 := by
      calc
        ‖z‖ ^ 2 ≤ ∑ i, F i z := cover z hz hs
        _ ≤ ∑ i, a * G i z := Finset.sum_le_sum fun i _ => poincare z hz hs i
        _ = a * ∑ i, G i z := (Finset.mul_sum _ _ _).symm
        _ ≤ a * (b * ‖z‖ ^ 2) := mul_le_mul_of_nonneg_left (overlap z hz hs) ha
        _ = a * b * ‖z‖ ^ 2 := (mul_assoc _ _ _).symm
    by_contra hne
    have strict := mul_lt_mul_of_pos_right hab (pow_pos (norm_pos_iff.mpr hne) 2)
    rw [one_mul] at strict
    exact (not_lt_of_ge bound) strict
  have uniqueOn (x : U) (hx : x ∈ Z) (y : U) (hy : y ∈ Z) (eq : S x = S y) : x = y := by
    apply sub_eq_zero.mp
    apply trivialKernel (x - y) (Z.sub_mem hx hy)
    rw [map_sub, eq, sub_self]
  refine ⟨?_, uniqueOn⟩
  intro x y eq
  exact Subtype.ext (uniqueOn x.val x.property y.val y.property eq)

#print axioms n6WeakKernelSampleUniqueness
end Q484.PackSeven
