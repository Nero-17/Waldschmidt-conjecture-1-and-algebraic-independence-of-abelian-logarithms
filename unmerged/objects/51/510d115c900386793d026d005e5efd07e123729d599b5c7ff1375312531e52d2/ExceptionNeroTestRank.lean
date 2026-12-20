import Q484.Crystal.ExceptionNeroEvenAnchor
import Q484.Crystal.ExceptionNeroEvenKernel
import Q484.Crystal.ExceptionNeroThreeBase

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

/-- Only the simultaneous even-coordinate test is needed at the actual
comparison point. The test quantifies one anchor for the whole family. -/
theorem exceptionNeroTestRank (k : Type) [Field k] [CharZero k]
    {K α ι : Type} [Field K] [CharZero K] [Algebra k K]
    (M : α → ι → Frame K) (s : Finset α) (e : Fin s.card ≃ ↥s)
    (g : ι → Frame K) (spanG : Submodule.span K (Set.range g) = ⊤)
    (ha : ∀ d i j, g d i j ∈ Set.range (algebraMap k K))
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, g d * X r = X r * M (e r) d)
    (test : ∀ p : MvPolynomial (Fin s.card × Fin 3) k,
      ∀ a : Fin s.card → Fin 5 → ℕ,
        eval (neroEvenEntry (fun i => fiveShears (fun j => (a i j : k)))) p ≠ 0 →
        aeval (neroEvenEntry X) p ≠ 0) :
    Algebra.trdeg k (periodField k (endoEntries M) s) = ((3*s.card : ℕ) : Cardinal) := by
  have hi : AlgebraicIndependent k (neroEvenEntry X) := by
    apply algebraicIndependent_iff.mpr
    intro p hp
    by_contra hn
    obtain ⟨a,ha'⟩ := exceptionNeroEvenAnchor p hn
    exact test p a ha' hp
  exact exceptionNeroThreeActual k M s e g spanG ha X detX inter (neroEvenKernel X detX hi)

#print axioms exceptionNeroTestRank
end Q484.Crystal
