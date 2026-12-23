import JActualHeightMarkedParameterUnit
namespace Q484.Height
theorem actualMarkedParameterUnit_of_reduction
    {R k K : Type*} [CommRing R] [Field k] [NormedField K]
    (ρ : R →+* k) (f : R →+* K)
    (unit : ∀ x : R, ρ x ≠ 0 → ‖f x‖ = 1)
    (A B d a₁ a₂ a₃ a₄ a₆ : R)
    (heq : B ^ 2 + a₁ * A * B * d + a₃ * B * d ^ 3 =
      A ^ 3 + a₂ * A ^ 2 * d ^ 2 +
        a₄ * A * d ^ 4 + a₆ * d ^ 6)
    (hdρ : ρ d = 0) (hAρ : ρ A ≠ 0) (hd : f d ≠ 0) :
    let t := -(f A / (f d) ^ 2) / (f B / (f d) ^ 3)
    t ≠ 0 ∧ ∃ u : K, ‖u‖ = 1 ∧ f d = t * u := by
  have hred : (ρ B) ^ 2 = (ρ A) ^ 3 := by
    simpa [map_add, map_mul, map_pow, hdρ] using congrArg ρ heq
  have hBρ : ρ B ≠ 0 := by
    intro hz
    have hzA : (ρ A) ^ 3 = 0 := by
      rw [← hred, hz]
      norm_num
    exact (pow_ne_zero 3 hAρ) hzA
  exact actualMarkedParameterUnit (f A) (f B) (f d)
    (unit A hAρ) (unit B hBρ) hd
end Q484.Height
