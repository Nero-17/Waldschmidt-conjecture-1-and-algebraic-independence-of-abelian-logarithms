import Q484.Crystal.ExceptionScalar

namespace Q484.Crystal
open Q484.JointCrystal Module
variable {K E H : Type} [Field K] [AddCommGroup E] [Module K E]
  [AddCommGroup H] [Module K H]

/-- The dual Betti basis evaluates the comparison on the first de Rham
basis vector. The zero denominator is the point at infinity. -/
theorem exceptionAndreColumn (k : Type) [Field k] [Algebra k K]
    (w : Basis (Fin 2) K E) (b : Basis (Fin 2) K H) (e : E ≃ₗ[K] H) :
    cmHodgeLine k (LinearMap.toMatrix w b e.toLinearMap) ↔
      b.dualBasis 0 (e (w 0)) = 0 ∨
      b.dualBasis 1 (e (w 0)) / b.dualBasis 0 (e (w 0)) ∈ Set.range (algebraMap k K) := by
  let B := LinearMap.toMatrix w b e.toLinearMap
  have col (i : Fin 2) : b.dualBasis i (e (w 0)) = B i 0 := by
    simp [B, LinearMap.toMatrix_apply, Basis.dualBasis_apply]
  rw [col, col]
  by_cases h : B 0 0 = 0
  · have hn : B 1 0 ≠ 0 := by
      intro hz
      have he : e (w 0) = 0 := by
        apply b.repr.injective
        rw [map_zero b.repr]
        ext i
        change b.repr (e (w 0)) i = 0
        have hi : B i 0 = 0 := by fin_cases i <;> assumption
        simpa [B, LinearMap.toMatrix_apply] using hi
      exact w.ne_zero 0 (e.injective (he.trans (map_zero e).symm))
    refine ⟨fun _ => Or.inl h, fun _ => ⟨B 1 0, ![0,1], hn, ?_⟩⟩
    intro i
    change B i 0 = _
    fin_cases i <;> simp [h]
  · rw [or_iff_right h]
    simpa only [one_mul] using
      exceptionHodgeScalar k B B 1 h one_ne_zero rfl (by rw [one_mul])

/-- The relative algebraic closure realizes the algebraic projective
points over the rationals without choosing a separate embedding. -/
theorem exceptionAndreAlgebraic [CharZero K]
    (w : Basis (Fin 2) K E) (b : Basis (Fin 2) K H) (e : E ≃ₗ[K] H) :
    cmHodgeLine (algebraicClosure ℚ K) (LinearMap.toMatrix w b e.toLinearMap) ↔
      b.dualBasis 0 (e (w 0)) = 0 ∨
      IsAlgebraic ℚ (b.dualBasis 1 (e (w 0)) / b.dualBasis 0 (e (w 0))) := by
  rw [exceptionAndreColumn]
  refine or_congr Iff.rfl ?_
  constructor
  · rintro ⟨a,ha⟩
    rw [← ha]
    exact mem_algebraicClosure_iff.mp a.property
  · intro ha
    exact ⟨⟨_,mem_algebraicClosure_iff.mpr ha⟩,rfl⟩

#print axioms exceptionAndreColumn
#print axioms exceptionAndreAlgebraic
end Q484.Crystal


