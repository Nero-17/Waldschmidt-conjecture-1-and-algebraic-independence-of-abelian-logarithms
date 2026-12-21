import Q484.HeightFull.MarkedIndependentOrder
import Q484.HeightFull.MarkedOrdinateNonzero
import Q484.HeightComplex.FactorModeColumns
namespace Q484.HeightFull
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection
open scoped Classical
variable {F I G : Type} [Field F] [CharZero F] [Fintype I] [LinearOrder I]
  [AddCommGroup G] {g₂ g₃ : F}

theorem markedOriginalOrder [Nonempty I] (P : I → (markedShort g₂ g₃).Point) (ind : LinearIndependent ℤ P)
    (e : I → ℤ) (he : ∀ i, e i ≠ 0) (φ : G →+ (markedShort g₂ g₃).Point)
    (Q : ∀ i, upperMarks i → G) (eq : ∀ i j, φ (Q i j) = e i • P j.val) :
    (∀ i j, (2:ℕ) • Q i j ≠ 0) ∧
    (∃ originPt : (markedShort g₂ g₃).Point, addOrderOf originPt = 0) ∧
    (∀ i j, markedY (φ (Q i j)) ≠ 0) := by
  have inf (i) (j : upperMarks i) : addOrderOf (φ (Q i j)) = 0 := by
    rw [eq]
    exact markedIndependentOrder ind j.val (e i) (he i)
  have two (i) (j : upperMarks i) : (2:ℕ) • φ (Q i j) ≠ 0 := by
    intro hz
    have hd := addOrderOf_dvd_iff_nsmul_eq_zero.mpr hz
    rw [inf] at hd
    norm_num at hd
  refine ⟨?_,?_,fun i j => (markedOrdinateNonzero _).mp (two i j)⟩
  · intro i j hz
    apply two i j
    rw [← map_nsmul,hz,map_zero]
  · obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨_,inf i ⟨i,le_rfl⟩⟩

theorem markedOriginalFree {H : Type*} [AddCommGroup H] (P : I → H)
    (ind : LinearIndependent ℤ P) (e : I → ℤ) (he : ∀ i, e i ≠ 0)
    (q : ∀ i, upperMarks i → H) (eq : ∀ i j, q i j = e i • P j.val) :
    ∀ i, LinearIndependent ℤ (q i) := by
  intro i
  have sub : LinearIndependent ℤ (fun j : upperMarks i => P j.val) :=
    ind.comp Subtype.val Subtype.val_injective
  apply Fintype.linearIndependent_iff.mpr
  intro a ha j
  have h : ∑ k : upperMarks i, (a k * e i) • P k.val = 0 := by
    simpa only [eq,mul_smul] using ha
  exact (mul_eq_zero.mp (Fintype.linearIndependent_iff.mp sub _ h j)).resolve_right (he i)

#print axioms markedOriginalOrder
#print axioms markedOriginalFree
end Q484.HeightFull
