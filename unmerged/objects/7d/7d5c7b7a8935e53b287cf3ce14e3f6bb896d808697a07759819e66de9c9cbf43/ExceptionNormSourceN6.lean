import Q484.Crystal.ExceptionNormCoreN6
import Q484.Crystal.ExceptionNormMateCastN6
import Q484.Crystal.ExceptionNormComplexN6
import Q484.Crystal.ExceptionNormDescentN6
import Q484.Crystal.ExceptionNeroEvenNonzero

namespace Q484.Crystal
open MvPolynomial
variable {I L K : Type} [Field L] [Field K] [Algebra L K]

theorem exceptionNormSignsN6 (bar : L ≃+* L) (f : MvPolynomial (I × Fin 3) L)
    (x y : I → NeroSL K) (hs : ∀ i, (y i).val = (x i).val ∨ (y i).val = -(x i).val) :
    aeval (neroNormCoordinatesN6 x) (neroNormPolyN6 bar f) =
      aeval (neroNormCoordinatesN6 y) (neroNormPolyN6 bar f) := by
  let J := neroMateSL (RingEquiv.refl K)
  have he : neroEvenCoordsN6 (fun i => J (x i)) = neroEvenCoordsN6 (fun i => J (y i)) := by
    apply neroEvenCoordsN6_sign
    intro i
    rcases hs i with h | h
    · left
      simp [J,neroMateSL,h]
    · right
      simp [J,neroMateSL,h]
  simp only [neroNormPolyN6,map_mul,neroNormCastN6_aeval,neroNormMateCastN6_aeval,
    neroEvenCoordsN6_sign x y hs]
  rw [he]

theorem exceptionNormSourceN6 [CharZero K] (k L : Type) [Field k] [CharZero k]
    [Field L] [CharZero L] [Algebra L ℂ] [Algebra k K] [Algebra L K]
    [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K] [IsScalarTower ℚ L K]
    (bar : L ≃+* L) (hb : ∀ a, bar (bar a) = a)
    {s : ℕ} (x : Fin s → NeroSL K) (f : MvPolynomial (Fin s × Fin 3) k)
    (hn : f ≠ 0) (hz : aeval (neroEvenCoordsN6 x) f = 0) :
    ∃ P : MvPolynomial (Fin s × Fin 2 × Fin 2) L,
      let F := fun g : Fin s → NeroSL L => eval (neroNormCoordinatesN6 g) P
      let Q := MvPolynomial.map (algebraMap L ℂ) P
      (∀ g, bar (F (fun i => neroMateSL bar (g i))) = F g) ∧
      (∃ y, F y ≠ 0) ∧ aeval (neroNormCoordinatesN6 x) P = 0 ∧
      (∀ g, eval (neroCoordinates (fun i => neroGateCast (g i))) Q = algebraMap L ℂ (F g)) ∧
      (∀ g h : Fin s → NeroSL ℂ, (∀ i, (h i).val = (g i).val ∨ (h i).val = -(g i).val) →
        eval (neroCoordinates g) Q = eval (neroCoordinates h) Q) := by
  obtain ⟨q,hq,hx⟩ := exceptionNormDescentN6 k L _ f hn hz
  obtain ⟨B,hd,hy⟩ := neroEvenNonzero q hq
  let y : Fin s → NeroSL L := fun i => ⟨B i,hd i⟩
  obtain ⟨fixed,nonzero⟩ := exceptionNormCoreN6 bar hb q y hy
  refine ⟨neroNormPolyN6 bar q,fixed,nonzero,exceptionNormZeroN6 bar q x hx,
    neroNormComplexN6_cast _,?_⟩
  intro g h hs
  rw [neroNormComplexN6_aeval,neroNormComplexN6_aeval]
  exact exceptionNormSignsN6 bar q g h hs

#print axioms exceptionNormSourceN6
end Q484.Crystal
