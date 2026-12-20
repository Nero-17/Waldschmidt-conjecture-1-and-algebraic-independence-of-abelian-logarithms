import Q484.HeightFull.FiniteKummerEnd

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open WeierstrassCurve.Affine Q484.Geometry

variable {I K L : Type} [Fintype I] [Field K] [Field L] [Algebra K L]
    [DecidableEq K] [DecidableEq L] (W : WeierstrassCurve.Affine K)

theorem markedEndIndependent_of_nonCM (P : I → W.Point)
    (ind : LinearIndependent ℤ P)
    (B : AbelianVariety K) (b : B.pointsOver L ≃+ Point (W.baseChange L))
    (x : I → B.pointsOver L)
    (base : ∀ i, b (x i) = weierstrassBasePoint W L (P i))
    (nonCM : ∀ (d : B.pointsOver L →+ B.pointsOver L) (u : B.variety ⟶ B.variety),
      (∀ y, (d y).toMul = y.toMul ≫ u) → ∃ n : ℤ, ∀ y, d y = n • y) :
    markedEndIndependent B x := by
  intro D hD hsum
  choose u hu using hD
  choose n hn using fun i => nonCM (D i) (u i) (hu i)
  have inj : Function.Injective (weierstrassBasePoint W L) := by
    refine (injective_iff_map_eq_zero _).mpr ?_
    intro y hy
    cases y with
    | zero => rfl
    | some x y hxy => cases hy
  have h : (∑ i, n i • P i) = 0 := by
    apply inj
    have he := congrArg b hsum
    simp only [map_sum,hn,map_zsmul,base,map_zero] at he
    simpa only [map_sum,map_zsmul,map_zero] using he
  intro i
  apply AddMonoidHom.ext
  intro y
  rw [hn,Fintype.linearIndependent_iff.mp ind n h i,zero_smul]
  rfl

#print axioms markedEndIndependent_of_nonCM
end Q484.Height

