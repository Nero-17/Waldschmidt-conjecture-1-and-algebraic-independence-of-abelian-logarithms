import Q484.HeightComplex.SchemeDivMark
namespace Q484.Height
open Q484.HeightFull Q484.Geometry CategoryTheory AlgebraicGeometry ComplexFactor MarkedProjection
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 1300000
variable {I H : Type} [LinearOrder I] [Fintype I] [AddCommGroup H]
    {L F : Type} [Field L] [Field F] [Algebra L F]
    {G B : Over (Spec (.of L))} [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B]

theorem markedOrbitMultipleGood (datum : MarkedProjectionData G B F (upperMarks (I:=I)))
    (Rstar : schemePoints G (Over.mk (𝟙 (Spec (.of L)))))
    (φ₀ : schemePoints B (Over.mk (𝟙 (Spec (.of L)))) →+ H)
    {points : I → H} (ind : LinearIndependent ℤ points)
    (labels : ∀ i j, φ₀ (datum.mark i j) = points j.val)
    (base : ∀ i, letI := datum.isMon i
                 φ₀ (markedGroundMap (datum.baseMap i) Rstar) = points i)
    (n : ℕ) (hn : 2 ≤ n) :
    Good (datum.base (restrictPoints G (fieldPointArrow L F) (n • Rstar))) datum.marks ∧
    ∀ i j, MarkedProjection.marks datum.marks i j ≠ 0 := by
  letI : ∀ i, IsMonHom (datum.baseMap i) := datum.isMon
  have hg := markedGroundUnitGood Rstar datum.baseMap φ₀ ind labels base n hn
  let res := restrictPoints B (fieldPointArrow L F)
  have inj : Function.Injective res := fieldPoints_injective L F B
  constructor
  · intro i
    change mapFieldPoints (datum.baseMap i) (restrictPoints G (fieldPointArrow L F) (n • Rstar)) ≠ 0 ∧ _
    have h : datum.base (restrictPoints G (fieldPointArrow L F) (n • Rstar)) i =
        res (markedGroundMap (datum.baseMap i) (n • Rstar)) := (markedOrbitNatural F _ _).symm
    refine ⟨?_,?_⟩
    · rw [← markedOrbitNatural]
      exact (map_ne_zero_iff res inj).mpr (hg i).1
    · intro j
      rw [h]
      change _ ≠ res (datum.mark i j) ∧ _ ≠ -res (datum.mark i j)
      rw [← map_neg]
      exact ⟨inj.ne ((hg i).2 j).1,inj.ne ((hg i).2 j).2⟩
  · rintro (i|i) j
    · change res (datum.mark i j) ≠ 0
      apply (map_ne_zero_iff res inj).mpr
      intro h
      exact ind.ne_zero j.val ((labels i j).symm.trans ((congrArg φ₀ h).trans (map_zero φ₀)))
    · exact Empty.elim j

#print axioms markedOrbitMultipleGood
end Q484.Height
