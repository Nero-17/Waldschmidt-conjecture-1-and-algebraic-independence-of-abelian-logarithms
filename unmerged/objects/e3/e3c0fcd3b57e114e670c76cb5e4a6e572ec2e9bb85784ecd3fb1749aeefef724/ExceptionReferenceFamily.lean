import Q484.Crystal.ExceptionTransportFrame
import Q484.Crystal.ExceptionGenerator

namespace Q484.Crystal
open Q484.JointCrystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

/-- Use one Betti realization of the reference algebra for every target.
The transport X goes from the reference to the target. -/
theorem exceptionReferenceFamily
    {M : α → ι → M₂} {s : Finset α} (e : Fin s.card ≃ ↥s)
    (A : ι → M₂) (spanA : Submodule.span K (Set.range A) = ⊤)
    (X : Fin s.card → M₂) (detX : ∀ r, (X r).det = 1)
    (inter : ∀ r d, X r * A d = M (e r) d * X r)
    (pick : Fin (3*s.card) → Fin s.card × Fin 2 × Fin 2)
    (free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2))
    (C : M₂) (hc : C.det ≠ 0) (U : ι → M₂)
    (hu : ∀ d i j, U d i j ∈ Set.range (algebraMap k K))
    (hcA : ∀ d, C * A d = U d * C)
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
  let f := exceptionTransportFrame (M := M) (s := s) e A spanA X detX inter pick free C hc U hu hcA
  exact ⟨f, exceptionGenerator f ρ E j basis generated realize descend hab swap hq hn square⟩

#print axioms exceptionReferenceFamily
end Q484.Crystal
