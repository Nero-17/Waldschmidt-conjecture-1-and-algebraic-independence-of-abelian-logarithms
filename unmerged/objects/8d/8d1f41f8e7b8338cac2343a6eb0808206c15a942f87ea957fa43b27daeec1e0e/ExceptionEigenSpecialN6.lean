import Q484.Crystal.ExceptionSpecialPairN6
import Q484.Crystal.ExceptionEigenCommonN6

namespace Q484.Crystal
variable {K α D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

theorem exceptionEigenSpecialN6 (A : D →ₐ[ℚ] M₂) (N : α → D → M₂)
    (B : α → M₂) (hd : ∀ i, (B i).det = 1)
    (hB : ∀ i x, B i * N i x = A x * B i)
    (ζ j : D) (hζ : ζ ^ 2 + ζ + 1 = 0) (hj : j * ζ = ζ ^ 2 * j)
    (hs : j ^ 2 = -1) (z : K) (hz : z ^ 2 = -3) :
    let d := 2 * ζ + 1
    ∃ (A' : D →ₐ[ℚ] M₂) (B' : α → M₂),
      j * j = -1 ∧ j * d = (-d) * j ∧ A' d = !![z,0;0,-z] ∧
      (∀ i, (B' i).det = 1) ∧ (∀ i x, B' i * N i x = A' x * B' i) ∧
      ∃ C : M₂, C.det = 1 ∧ (∀ x, A' x * C = C * A x) ∧
        ∀ i, B' i = C * B i := by
  intro d
  obtain ⟨_, anti, jsq⟩ := exceptionSpecialOriginN6 ζ j hζ hj hs
  obtain ⟨sq, swap, neg⟩ := exceptionSpecialPairN6 A ζ j hζ hj hs
  obtain ⟨C, A', hC, diag, move, det, equiv⟩ :=
    exceptionEigenCommonN6 A N B hd hB d j z hz sq swap neg
  exact ⟨A', fun i => C * B i, (pow_two j).symm.trans jsq, anti, diag,
    det, equiv, C, hC, fun x => (move x).symm, fun _ => rfl⟩

#print axioms exceptionEigenSpecialN6
end Q484.Crystal
