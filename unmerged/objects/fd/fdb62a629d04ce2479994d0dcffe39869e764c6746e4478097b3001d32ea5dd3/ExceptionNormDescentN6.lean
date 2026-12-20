import Q484.JointCrystal.KernelMany

namespace Q484.Crystal
open MvPolynomial

/-- A relation over algebraic coefficients yields a relation over any
other coefficient field in the same characteristic-zero ambient field. -/
theorem exceptionNormDescentN6 {K σ : Type} [Field K] [CharZero K]
    (k L : Type) [Field k] [CharZero k] [Field L] [CharZero L]
    [Algebra k K] [Algebra L K] [Algebra.IsAlgebraic ℚ k]
    [IsScalarTower ℚ k K] [IsScalarTower ℚ L K]
    (x : σ → K) (P : MvPolynomial σ k) (hne : P ≠ 0) (hz : aeval x P = 0) :
    ∃ Q : MvPolynomial σ L, Q ≠ 0 ∧ aeval x Q = 0 := by
  by_contra h
  have hi : AlgebraicIndependent L x := by
    apply algebraicIndependent_iff.mpr
    intro Q hQ
    by_contra hn
    exact h ⟨Q,hn,hQ⟩
  have hq : AlgebraicIndependent ℚ x := hi.restrictScalars (algebraMap ℚ L).injective
  exact hne (algebraicIndependent_iff.mp (hq.extendScalars k) P hz)

#print axioms exceptionNormDescentN6
end Q484.Crystal
