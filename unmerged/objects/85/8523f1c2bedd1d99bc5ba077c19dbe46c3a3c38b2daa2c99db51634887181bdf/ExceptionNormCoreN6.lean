import Q484.Crystal.ExceptionNormCastN6
import Q484.Crystal.ExceptionNormFixedN6
import Q484.Crystal.ExceptionNormProductN6
namespace Q484.Crystal
open MvPolynomial
variable {I L : Type} [Field L]
noncomputable def neroNormPolyN6 (bar : L ≃+* L) (f : MvPolynomial (I × Fin 3) L) :=
  neroNormCastN6 f * neroNormMateN6 bar (neroNormCastN6 f)

theorem neroNormPolyN6_eval (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    (f : MvPolynomial (I × Fin 3) L) (x : I → NeroSL L) :
    eval (neroNormCoordinatesN6 x) (neroNormPolyN6 bar f) =
      neroNormN6 bar (fun g => eval (neroEvenCoordsN6 g) f) x := by
  unfold neroNormPolyN6 neroNormN6
  rw [map_mul,neroNormCastN6_eval,neroNormMateN6_eval bar hb,neroNormCastN6_eval]

theorem exceptionNormCoreN6 [Fintype I] [Infinite L]
    (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    (f : MvPolynomial (I × Fin 3) L) (x : I → NeroSL L)
    (hx : eval (neroEvenCoordsN6 x) f ≠ 0) :
    let F := fun g : I → NeroSL L => eval (neroNormCoordinatesN6 g) (neroNormPolyN6 bar f)
    (∀ g, bar (F (fun i => neroMateSL bar (g i))) = F g) ∧
    ∃ y, F y ≠ 0 := by
  intro F
  constructor
  · intro g
    unfold F
    rw [neroNormPolyN6_eval bar hb,neroNormPolyN6_eval bar hb]
    exact exceptionNormFixedN6 bar hb (fun z => eval (neroEvenCoordsN6 z) f)
      (fun z y h => (neroEvenEvalN6_sign f z y (fun i => Or.inr (h i))).symm) g
  · have hp : eval (neroNormCoordinatesN6 x) (neroNormCastN6 f) ≠ 0 := by
      rwa [neroNormCastN6_eval]
    let y := fun i => neroMateSL bar (x i)
    have hq : eval (neroNormCoordinatesN6 y) (neroNormMateN6 bar (neroNormCastN6 f)) ≠ 0 := by
      rw [neroNormMateN6_eval bar hb,neroNormCastN6_eval,
        ← neroEvenEvalN6_sign f x _ (fun i => Or.inr (exceptionMateTwiceN6 bar hb (x i)))]
      exact (map_ne_zero bar).mpr hx
    obtain ⟨z,hz,hw⟩ := exceptionNormProductN6 (neroNormCastN6 f)
      (neroNormMateN6 bar (neroNormCastN6 f)) ⟨x,hp⟩ ⟨y,hq⟩
    refine ⟨z,?_⟩
    unfold F neroNormPolyN6
    rw [map_mul]
    exact mul_ne_zero hz hw

theorem exceptionNormZeroN6 {K : Type} [Field K] [Algebra L K]
    (bar : L ≃+* L) (f : MvPolynomial (I × Fin 3) L) (x : I → NeroSL K)
    (hx : aeval (neroEvenCoordsN6 x) f = 0) :
    aeval (neroNormCoordinatesN6 x) (neroNormPolyN6 bar f) = 0 := by
  rw [neroNormPolyN6,map_mul,neroNormCastN6_aeval,hx,zero_mul]

#print axioms exceptionNormCoreN6
#print axioms exceptionNormZeroN6
end Q484.Crystal

