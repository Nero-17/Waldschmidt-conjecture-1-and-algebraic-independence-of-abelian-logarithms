import Q484.Mixed.Statement
namespace Q484.Mixed
open Q484.Geometry
open scoped CategoryTheory.MonObj

theorem n14ZeroT {K L : Type} [Field K] [NontriviallyNormedField L] [CharZero L]
    [Algebra K L] (p : ℕ) [Fact p.Prime] [NormedAlgebra ℚ_[p] L]
    (A : AbelianVariety K) (E : VectorExtension A) (n : ℕ) (C : E.parameters (Fin n))
    (log : E.points →+ (Fin n → L)) (hn : E.normalizedLog p C log)
    (ind : ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
      AlgebraicIndependent K (log x)) :
    E.normalizedLog p C log ∧
    ∀ x : E.points, A.cyclicDense (E.project (fieldSource K) x) →
    ∀ (T : Type) [IsEmpty T] (a : T → Kˣ) (f : Kˣ →* Multiplicative L),
      AlgebraicIndependent K (Sum.elim (log x) (fun i => (f (a i)).toAdd)) ∧
      ∀ [Fintype T] (m : T → ℤ), (∏ i, (a i) ^ m i) = 1 := by
  refine ⟨hn,?_⟩
  intro x hx T empty a f
  let drop : Fin n ⊕ T → Fin n := Sum.elim id isEmptyElim
  have hi : Function.Injective drop := by
    rintro (i|i) (j|j) h
    · exact congrArg Sum.inl (show i = j from h)
    · exact isEmptyElim j
    · exact isEmptyElim i
    · exact isEmptyElim i
  have eq : Sum.elim (log x) (fun i => (f (a i)).toAdd) = log x ∘ drop := by
    funext i
    cases i with
    | inl j => rfl
    | inr j => exact isEmptyElim j
  rw [eq]
  exact ⟨(ind x hx).comp drop hi, fun m => Fintype.prod_empty (fun i => a i ^ m i)⟩
end Q484.Mixed
