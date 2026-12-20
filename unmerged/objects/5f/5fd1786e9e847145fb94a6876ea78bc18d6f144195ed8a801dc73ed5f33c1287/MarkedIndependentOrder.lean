import Q484.HeightFull.MarkedUnitPointSlope
namespace Q484.HeightFull
open scoped Classical
variable {I G H : Type} [Fintype I] [AddCommGroup G] [AddCommGroup H]

theorem markedIndependentZsmul {P : I → G} (ind : LinearIndependent ℤ P)
    (i : I) (n : ℤ) (hn : n ≠ 0) : n • P i ≠ 0 := by
  intro eq
  let a : I → ℤ := fun j => if i = j then n else 0
  have h : ∑ j, a j • P j = 0 := by
    rw [Finset.sum_eq_single i]
    · simpa [a] using eq
    · intro j _ hj
      simp [a,Ne.symm hj]
    · simp
  simpa [a,hn] using Fintype.linearIndependent_iff.mp ind a h i

theorem markedIndependentOrder {P : I → G} (ind : LinearIndependent ℤ P)
    (i : I) (n : ℤ) (hn : n ≠ 0) : addOrderOf (n • P i) = 0 := by
  by_contra ne
  have h : addOrderOf (n • P i) • (n • P i) = 0 :=
    addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  apply markedIndependentZsmul ind i ((addOrderOf (n • P i) : ℤ) * n)
    (mul_ne_zero (Int.natCast_ne_zero.mpr ne) hn)
  rw [mul_smul,Int.natCast_zsmul]
  exact h

theorem markedIndependentMapOrder {P : I → G} (ind : LinearIndependent ℤ P)
    (φ : G →+ H) (inj : Function.Injective φ) (i : I) (n : ℤ) (hn : n ≠ 0) :
    addOrderOf (φ (n • P i)) = 0 := by
  have h : addOrderOf (φ (n • P i)) • (n • P i) = 0 := by
    apply inj
    rw [map_nsmul,map_zero]
    exact addOrderOf_dvd_iff_nsmul_eq_zero.mp dvd_rfl
  rw [← addOrderOf_dvd_iff_nsmul_eq_zero,markedIndependentOrder ind i n hn] at h
  exact zero_dvd_iff.mp h

#print axioms markedIndependentMapOrder
end Q484.HeightFull
