import Q484.Crystal.ExceptionSpecialOriginN6

namespace Q484.Crystal
variable {D K : Type} [Ring D] [Algebra ℚ D] [Field K] [CharZero K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionSpecialPairN6 (A : D →ₐ[ℚ] M₂) (ζ j : D)
    (hz : ζ^2 + ζ + 1 = 0) (hj : j * ζ = ζ^2 * j) (hs : j^2 = -1) :
    let d := 2 * ζ + 1
    A d * A d = (-3 : K) • (1 : M₂) ∧ A j * A d = -(A d * A j) ∧ A j * A j = -1 := by
  intro d
  obtain ⟨sq, anti, jsq⟩ := exceptionSpecialOriginN6 ζ j hz hj hs
  change d ^ 2 = -3 at sq
  change j * d = -d * j at anti
  refine ⟨?_, ?_, ?_⟩
  · rw [← map_mul, ← pow_two, sq, map_neg, map_ofNat, neg_smul]
    congr 1
    rw [show (3 : K) = 1 + 1 + 1 by norm_num, add_smul, add_smul, one_smul]
    norm_num
  · rw [← map_mul, anti, map_mul, map_neg, neg_mul]
  · rw [← map_mul, ← pow_two, jsq, map_neg, map_one]

#print axioms exceptionSpecialPairN6
end Q484.Crystal
