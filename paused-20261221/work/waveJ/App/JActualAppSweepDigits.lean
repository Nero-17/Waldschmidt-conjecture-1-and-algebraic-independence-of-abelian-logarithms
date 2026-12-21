import Q484.Spectral.LatticeErrorDigits
import Q484.Spectral.SweepDyadic
namespace Q484.Spectral
open scoped Classical
attribute [local instance] FixedPorts.positive LatticePorts.positive
variable {r R n : ℕ} {A : Type} [Fintype A] {P : A → FixedPorts r R}
  {g : Fin r → ℝ} (c : PortChoice P g)
  (e : Fin n ≃ (Fin r → Fin R) × Fin (R^3))

set_option maxHeartbeats 1000000 in
theorem discardedSweepDigits (b q : ℕ) (E Z G : CellArray c ℝ)
    (split : ∀ x y, latticeCellMatrix c x y = ((E x y + (Z x y + G x y) : ℝ) : ℂ))
    (hZ : ∀ x y, ∃ a : ℤ, Z x y = (a : ℝ) / 2 ^ b)
    (hG : ∀ x y, ∃ a : ℤ, G x y = 2 ^ q * (a : ℝ))
    {I : Type} (s : Finset I) (weight : I → ℤ) (mask : I → Finset (Fin n))
    (fill : I → latticeFillings (chamberPorts P c)) :
    ∃ a : ℤ, (∑ i ∈ s, (weight i : ℝ) * ∏ j, latticeSample c e
      (if j ∈ mask i then E else Z + G) (fill i) j) = (a : ℝ) / 2^(b*n) := by
  apply sweep_error_denominator s n b (fun i j => latticeSample c e
    (if j ∈ mask i then E else Z + G) (fill i) j) weight
  intro i _ j
  have hsum : ∀ x y, ∃ a : ℤ, (Z + G) x y = (a : ℝ) / 2^b := by
    intro x y
    obtain ⟨z,hz⟩ := hZ x y
    obtain ⟨t,ht⟩ := hG x y
    refine ⟨z + 2^q * t * 2^b, ?_⟩
    rw [Matrix.add_apply,hz,ht]
    push_cast
    field_simp
    <;> ring
  by_cases hj : j ∈ mask i
  · rw [if_pos hj]
    exact latticeErrorDigits c b q E Z G split hZ hG _ _
  · rw [if_neg hj]
    exact hsum _ _

#print axioms discardedSweepDigits
end Q484.Spectral
