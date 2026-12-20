import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.HeightComplex.FactorModeColumns
namespace Q484.Height
open Q484.HeightFull Q484.Geometry CategoryTheory AlgebraicGeometry ComplexFactor
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1500000
variable {I H : Type} [LinearOrder I] [Fintype I] [AddCommGroup H]

theorem markedMultipleAvoid {points : I → H} (ind : LinearIndependent ℤ points)
    (n : ℕ) (hn : 2 ≤ n) (i j : I) (t : ℤ) (ht : -1 ≤ t ∧ t ≤ 1) :
    n • points i ≠ t • points j := by
  intro eq
  let a : I → ℤ := fun k => if k = i then n else 0
  let b : I → ℤ := fun k => if k = j then t else 0
  have h : ∑ k, (a k - b k) • points k = 0 := by
    simp only [sub_smul, Finset.sum_sub_distrib]
    simp [a,b,ite_smul,eq]
  have h' := Fintype.linearIndependent_iff.mp ind _ h i
  by_cases hij : i = j <;> simp [a,b,hij] at h' <;> omega

theorem markedGroundUnitGood {L : Type} [Field L] {G₀ B₀ : Over (Spec (CommRingCat.of L))}
    [GrpObj G₀] [IsCommMonObj G₀] [GrpObj B₀] [IsCommMonObj B₀]
    (Rstar : schemePoints G₀ (Over.mk (𝟙 (Spec (.of L)))))
    (baseMap : I → (G₀ ⟶ B₀)) [∀ i, IsMonHom (baseMap i)]
    (φ₀ : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) →+ H)
    {points : I → H} (ind : LinearIndependent ℤ points)
    {P : ∀ i : I, upperMarks i → schemePoints B₀ (Over.mk (𝟙 (Spec (.of L))))}
    (labels : ∀ i j, φ₀ (P i j) = points j.val)
    (base : ∀ i, φ₀ (markedGroundMap (baseMap i) Rstar) = points i)
    (n : ℕ) (hn : 2 ≤ n) :
    ∀ i, let b : schemePoints B₀ (Over.mk (𝟙 (Spec (.of L)))) := Additive.ofMul ((n • Rstar).toMul ≫ baseMap i)
         b ≠ 0 ∧ ∀ j, b ≠ P i j ∧ b ≠ -P i j := by
  intro i b
  have hb : φ₀ b = n • points i := by
    change φ₀ (markedGroundMap (baseMap i) (n • Rstar)) = _
    rw [map_nsmul,map_nsmul,base]
  constructor
  · intro h
    rw [h,map_zero] at hb
    exact markedMultipleAvoid ind n hn i i 0 (by simp) (by rw [zero_smul,hb])
  intro j
  constructor
  · intro h
    rw [h,labels] at hb
    exact markedMultipleAvoid ind n hn i j.val 1 (by simp) (by rw [one_smul,hb])
  · intro h
    rw [h,map_neg,labels] at hb
    exact markedMultipleAvoid ind n hn i j.val (-1) (by simp) (by rw [neg_one_smul,hb])
#print axioms markedGroundUnitGood
end Q484.Height
