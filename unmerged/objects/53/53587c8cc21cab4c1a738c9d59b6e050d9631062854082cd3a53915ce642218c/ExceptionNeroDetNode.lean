import Q484.Crystal.ExceptionFourRead
import Q484.Crystal.ExceptionNeroDetRead

namespace Q484.Crystal
open Matrix
variable {R K ι β D : Type} [CommRing R] [Field K] [Fintype D]

/-- Each designated pair uses two copies of the same comparison. Peel it off
before treating the remaining balanced summands. The determinant contributes
one copy of the common period, regardless of its source end. -/
theorem exceptionNeroDetNode (φ : R →+* K)
    (terms : Finset β) (s t : β → Finset ι) (col : β → ι → Fin 2)
    (coeff : β → R) (T : ι → Matrix (Fin 2) (Fin 2) R)
    (m : ℕ) (hs : ∀ h ∈ terms, (s h).card = m) (ht : ∀ h ∈ terms, (t h).card = m)
    (P U : Matrix (Fin 2) (Fin 2) K) (a b τ : K) (hp : P.det ≠ 0)
    (hu : U = P * !![a,0;0,b]) (hτ : U.det = τ)
    (G X : D → Matrix (Fin 2) (Fin 2) K)
    (hG : ∀ i, (G i).det = 1) (hX : ∀ i, (X i).det = 1)
    (x y : D → Fin 2 → K) :
    P.det^(Fintype.card D + m) *
      ((∏ i, (P⁻¹ * (U * (G i * X i))).det * (y i 0 - x i 1)) *
      exceptionFourReadPoly terms s t col (fun h => φ (coeff h))
        (fun i => P⁻¹ * (U * (T i).map φ))) =
    τ^(Fintype.card D + m) *
      ((∏ i, (exceptionNeroStepMap 1 K (x i,y i)).2.2.2 0) *
        φ (exceptionFourReadPoly terms s t col coeff T)) := by
  have pair (i : D) :
      P.det * ((P⁻¹ * (U * (G i * X i))).det * (y i 0 - x i 1)) =
      τ * (exceptionNeroStepMap 1 K (x i,y i)).2.2.2 0 := by
    have low : (exceptionNeroStepMap 1 K (x i,y i)).2.2.2 0 = y i 0 - x i 1 := by
      change (((1:ℕ):K) - ((0:ℕ):K)) * y i 0 - (((0:ℕ):K)+1) * x i 1 = _
      simp
    rw [low, ← mul_assoc, ← Matrix.det_mul, ← Matrix.mul_assoc,
      Matrix.mul_nonsing_inv P (isUnit_iff_ne_zero.mpr hp), one_mul,
      Matrix.det_mul, Matrix.det_mul, hG, hX, hτ, mul_one, mul_one]
  have pairs := Finset.prod_congr (s₁ := Finset.univ) rfl (fun i _ => pair i)
  have combine (a : K) (f : D → K) : (∏ i, a * f i) = a ^ Fintype.card D * ∏ i, f i := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ]
  rw [combine P.det, combine τ] at pairs
  rw [pow_add, pow_add, mul_mul_mul_comm, pairs,
    exceptionFourReadNode φ terms s t col coeff T m hs ht P U a b τ hp hu hτ]
  ring

#print axioms exceptionNeroDetNode
end Q484.Crystal

