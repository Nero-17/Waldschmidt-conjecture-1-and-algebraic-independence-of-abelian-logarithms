import Q484.SingleCrystal.ChainNodeMarkRead
import Q484.HeightFull.MarkedOrdinateNonzero
import Q484.HeightFull.MarkedUnitMapPoint
namespace Q484.HeightFull
open Q484.Height.ComplexFactor
open scoped Classical
variable {I K H : Type} [LinearOrder I] [Fintype I] [Field K] [CharZero K]
    [AddCommGroup H] {g₂ g₃ : K}


theorem chainNodeMarkReadSum {J : Type} [Fintype J]
    (q : ∀ i : I, upperMarks i → (markedShort g₂ g₃).Point)
    (read : (markedShort g₂ g₃).Point →+ H) (P : J → H) (ind : LinearIndependent ℤ P)
    (a : ∀ i : I, upperMarks i → J → ℤ) (ha : ∀ i k, ∃ j, a i k j ≠ 0)
    (eq : ∀ i k, read (q i k) = ∑ j, a i k j • P j) :
    (Nonempty I → ∃ pt : (markedShort g₂ g₃).Point, addOrderOf pt = 0) ∧
    (∀ i k, q i k ≠ 0) ∧ (∀ i k, markedY (q i k) ≠ 0) := by
  have nz (i : I) (k : upperMarks i) (n : ℕ) (hn : n ≠ 0) : n • q i k ≠ 0 := by
    intro hz
    have hd := congrArg read hz
    rw [map_nsmul,map_zero,eq,Finset.smul_sum] at hd
    have hsum : ∑ j, ((n:ℤ) * a i k j) • P j = 0 := by
      simpa only [mul_smul, natCast_zsmul] using hd
    obtain ⟨j,hj⟩ := ha i k
    exact mul_ne_zero (Int.natCast_ne_zero.mpr hn) hj
      (Fintype.linearIndependent_iff.mp ind _ hsum j)
  refine ⟨?_,?_,fun i k => (markedOrdinateNonzero _).mp (nz i k 2 (by decide))⟩
  · rintro ⟨i⟩
    refine ⟨q i ⟨i,le_rfl⟩,?_⟩
    by_contra h
    exact nz i ⟨i,le_rfl⟩ _ h (addOrderOf_nsmul_eq_zero _)
  · intro i k
    simpa only [one_nsmul] using nz i k 1 one_ne_zero

#print axioms chainNodeMarkReadSum
end Q484.HeightFull
