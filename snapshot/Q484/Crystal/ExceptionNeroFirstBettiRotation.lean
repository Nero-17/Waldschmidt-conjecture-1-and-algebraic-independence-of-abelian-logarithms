import Q484.Crystal.PairCMRotateActualN6
namespace Q484.Crystal.NeroFirstCopy
open Q484.JointCrystal Q484.MixedSlots WeierstrassCurve.Affine
theorem firstBettiRotation {F L : Type} [Field F] [Field L] [Algebra F L]
    [DecidableEq L] [Algebra L ℂ] [Algebra F ℂ] {E : Fin 3 → WeierstrassCurve.Affine F}
    (ref : ∀ i, CurveBetti (E i) L)
    (hi : ∀ i, LinearIndependent ℝ ![(ref i).Λ (1,0),(ref i).Λ (0,1)])
    (o : Fin 3) (w : F) (u : ℂ) (hu : u^2+u+1 = 0)
    (hw : algebraMap F ℂ w = 1+2*u)
    (model : pairCMShortModelN6 ref hi o u) :
    ∃ rot : AddMonoid.End (Point (((E o).baseChange L).baseChange ℂ)),
      ∀ z, (ref o).exp (((algebraMap F ℂ w - 1)/2)*z) = rot ((ref o).exp z) := by
  let e := (ref o).exp
  obtain ⟨s,hs⟩ := (ref o).hexp.hasRightInverse
  have desc (a b : ℂ) (h : e a = e b) : e (u*a) = e (u*b) := by
    apply sub_eq_zero.mp
    rw [← map_sub, ← mul_sub]
    exact pairCMRotateActualN6 ref hi o u hu model _ (by change e (a-b) = 0; rw [map_sub,h,sub_self])
  refine ⟨{ toFun := fun x => e (u*s x)
            map_zero' := (desc (s 0) 0 ((hs 0).trans e.map_zero.symm)).trans (by rw [mul_zero,map_zero])
            map_add' := ?_ }, ?_⟩
  · intro x y
    have h : e (s (x+y)) = e (s x+s y) := by
      rw [map_add,show e (s x) = x from hs x, show e (s y) = y from hs y]
      exact hs _
    rw [desc _ _ h,mul_add,map_add]
  · intro z
    rw [show (algebraMap F ℂ w - 1)/2 = u by rw [hw]; ring]
    exact desc z (s (e z)) (hs _).symm
#print axioms firstBettiRotation
end Q484.Crystal.NeroFirstCopy
