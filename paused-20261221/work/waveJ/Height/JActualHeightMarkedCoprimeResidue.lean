import JActualHeightMarkedReducedUnit
namespace Q484.Height
theorem actualMarkedParameterUnit_of_coprime
    {R k K : Type*} [CommRing R] [Field k] [NormedField K]
    (ρ : R →+* k) (f : R →+* K)
    (unit : ∀ x : R, ρ x ≠ 0 → ‖f x‖ = 1)
    (A B d a₁ a₂ a₃ a₄ a₆ : R)
    (heq : B ^ 2 + a₁ * A * B * d + a₃ * B * d ^ 3 =
      A ^ 3 + a₂ * A ^ 2 * d ^ 2 + a₄ * A * d ^ 4 + a₆ * d ^ 6)
    (hdρ : ρ d = 0) (hcop : IsCoprime A d) (hd : f d ≠ 0) :
    let t := -(f A / (f d) ^ 2) / (f B / (f d) ^ 3)
    t ≠ 0 ∧ ∃ u : K, ‖u‖ = 1 ∧ f d = t * u := by
  have hAρ : ρ A ≠ 0 := by
    obtain ⟨r,s,hrs⟩ := hcop
    intro hz
    have hzero : (0 : k) = 1 := by
      simpa [map_add,map_mul,hz,hdρ] using congrArg ρ hrs
    exact zero_ne_one hzero
  exact actualMarkedParameterUnit_of_reduction ρ f unit A B d a₁ a₂ a₃ a₄ a₆
    heq hdρ hAρ hd
end Q484.Height
