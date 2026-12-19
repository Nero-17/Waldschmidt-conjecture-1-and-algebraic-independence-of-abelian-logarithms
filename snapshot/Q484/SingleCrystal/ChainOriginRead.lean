import Q484.HeightFull.MarkedIndependentOrder
import Q484.HeightComplex.FactorModeColumns
namespace Q484.HeightFull
open Q484.Height.ComplexFactor
variable {I G H : Type} [LinearOrder I] [Fintype I] [AddCommGroup G] [AddCommGroup H]

theorem chainOriginRead (q : ∀ i : I, upperMarks i → G)
    (read : G →+ H) (P : I → H) (ind : LinearIndependent ℤ P)
    (e : I → ℤ) (he : ∀ i, e i ≠ 0)
    (diag : ∀ i, read (q i ⟨i,le_rfl⟩) = e i • P i) :
    Nonempty I → ∃ pt : G, addOrderOf pt = 0 := by
  rintro ⟨i⟩
  refine ⟨q i ⟨i,le_rfl⟩,?_⟩
  have hz := congrArg read (addOrderOf_nsmul_eq_zero (q i ⟨i,le_rfl⟩))
  rw [map_nsmul,map_zero,diag,← addOrderOf_dvd_iff_nsmul_eq_zero,
    markedIndependentOrder ind i _ (he i)] at hz
  exact zero_dvd_iff.mp hz

#print axioms chainOriginRead
end Q484.HeightFull
