import Q484.Crystal.ExceptionFourCayleyDense
import Q484.Crystal.ExceptionFourPolynomial
namespace Q484.Crystal
noncomputable section
variable {K : Type} [Field K] [CharZero K]

theorem exceptionFourRationalSlots (s : K) (hs : s^2 = -3) (N : ℕ) (hn : 0 < N) :
    ∃ z : Fin 4 × Fin 3 → ℤ,
      let v := fun i => (N : K) * (z i : K)
      let T := fourCayleyFrames s v
      let p := fun i => (T i 0 0, T i 0 1)
      let q := fun i => (T i 1 0, T i 1 1)
      fourCayleyValid v ∧ (∀ i, (T i).det = 1) ∧
        (exceptionFourMatrix p q).det ≠ 0 ∧
        ∀ (R : Type) [CommRing R] [Algebra K R] (x y : R) (a b : ℕ), a+b=4 →
          x^a*y^b ∈ Submodule.span K (Set.range (exceptionFourProducts x y p q)) := by
  obtain ⟨B,hd,hp⟩ := exceptionFourNonempty K
  obtain ⟨z,hv,ht,he⟩ := exceptionFourCayleyDense s hs (exceptionFourPolynomial K) B hd hp N hn
  rw [exceptionFourEval] at he
  refine ⟨z,hv,ht,he,?_⟩
  intro R _ _ x y a b hab
  exact exceptionFourSpan x y _ _ he a b hab

#print axioms exceptionFourRationalSlots
end
end Q484.Crystal
