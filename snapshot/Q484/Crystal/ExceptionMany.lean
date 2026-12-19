import Q484.JointCrystal.ManyNodeKernel
import Q484.JointCrystal.CMReferenceFrame

namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/-- Read the three standard chart coordinates per comparison matrix directly
from the rational anchor tests, retaining the prescribed reference action. -/
theorem exceptionMany (M : α → ι → Frame K) (s : Finset α)
    (e : Fin s.card ≃ ↥s) (A : ι → Frame K)
    (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → Frame K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * A d = M (e r) d * X r)
    (test : ∀ p : MvPolynomial (Empty ⊕ Slots (Fin s.card)) ℚ,
      ∀ a : Fin s.card → Fin 5 → ℕ, manyAnchorValue p a ≠ 0 →
        aeval (manyEntries Empty.elim X) p ≠ 0)
    (P : α → Frame K) (hd : ∀ i, (P i).det ≠ 0)
    (U : α → ι → Frame K)
    (ha : ∀ i d a b, U i d a b ∈ Set.range (algebraMap k K))
    (he : ∀ i d, P i * M i d = U i d * P i) :
    ∃ f : CMFrame k M s, f.A = A ∧ f.X = X ∧ f.e = e := by
  let order : Fin (3 * s.card) ≃ Fin s.card × Fin 3 :=
    Fintype.equivOfCardEq (by simp [Fintype.card_prod, Nat.mul_comm])
  have h := many_standard (manyNode_independent k X test)
  refine ⟨⟨e, A, spanA, X, detX, intertwine,
    chartIndex (fun _ => true) ∘ order, ?_, fun r => P (e r),
    fun r => hd (e r), fun r => U (e r), fun r => ha (e r),
    fun r => he (e r)⟩, rfl, rfl, rfl⟩
  exact h.comp order order.injective

#print axioms exceptionMany
end Q484.Crystal
