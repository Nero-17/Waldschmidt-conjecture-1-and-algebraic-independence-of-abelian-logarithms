import Q484.JointCrystal.CMReferenceHodge

namespace Q484.Crystal
open Q484.JointCrystal
variable (k : Type) {K : Type} [Field k] [Field K] [Algebra k K]

/-- In the CM eigenbasis, rescaling the second coordinate by the upper-right
coefficient of the exchange operator puts the latter in a rational model. -/
theorem exceptionHodgeScalar (B M : Matrix (Fin 2) (Fin 2) K) (x : K)
    (h : M 0 0 ≠ 0) (hx : x ≠ 0)
    (h₀ : B 0 0 = M 0 0) (h₁ : B 1 0 = x * M 1 0) :
    cmHodgeLine k B ↔ x * M 1 0 / M 0 0 ∈ Set.range (algebraMap k K) := by
  constructor
  · rintro ⟨c,a,hc,ha⟩
    refine ⟨a 1 / a 0, ?_⟩
    rw [map_div₀, ← h₁, ← h₀, ha 1, ha 0, mul_div_mul_left _ _ hc]
  · rintro ⟨r,hr⟩
    refine ⟨M 0 0, ![1,r], h, ?_⟩
    intro i
    fin_cases i
    · simpa using h₀
    · change B 1 0 = M 0 0 * algebraMap k K r
      rw [h₁, hr, mul_div_cancel₀ _ h]

#print axioms exceptionHodgeScalar
end Q484.Crystal
