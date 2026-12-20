import Q484.Crystal.ExceptionMany
import Q484.Crystal.ExceptionGenerator
namespace Q484.Crystal
open Q484.CrystalFull Q484.JointCrystal MvPolynomial

variable {K α ι : Type} [Field K] [CharZero K]
variable (k : Type) [Field k] [CharZero k] [Algebra k K]
  [Algebra.IsAlgebraic ℚ k] [IsScalarTower ℚ k K]

/- Read the three standard chart coordinates per comparison matrix directly
from the rational anchor tests, retaining the prescribed reference action. -/
local notation "M₂" => Matrix (Fin 2) (Fin 2) K
theorem exceptionManyGenerated (M : α → ι → Frame K) (s : Finset α)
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
    (he : ∀ i d, P i * M i d = U i d * P i)
    {D : Type} [Ring D] (ρ : D →+* M₂)
    (E : Subring D) (j : D) (basis : ι → D)
    (generated : ∀ d, basis d ∈ Subring.closure (insert j (E : Set D)))
    (realize : ∀ d, A d = ρ (basis d))
    (descend : ∀ x ∈ E, ρ x ∈ cmMatrices (⊥ : IntermediateField k K).toSubfield)
    {a b q : K} (hab : a ≠ b)
    (swap : ρ j * !![a, 0; 0, b] = !![b, 0; 0, a] * ρ j)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0)
    (square : ρ (j * j) = q • (1 : M₂)) :
    ∃ f : CMFrame k M s, f.generator := by
  obtain ⟨f, hf, _, _⟩ := exceptionMany k M s e A spanA X detX intertwine test P hd U ha he
  refine ⟨f, exceptionGenerator f ρ E j basis generated ?_ descend hab swap hq hn square⟩
  intro d
  rw [hf, realize]

#print axioms exceptionManyGenerated
end Q484.Crystal

