import Q484.JointCrystal.CMReferenceAF
import Q484.JointCrystal.CMReferenceDescent
import Q484.JointCrystal.CMReferenceCost
import Q484.JointCrystal.CMReferenceRank

namespace Q484.JointCrystal
open Q484.Crystal
variable {k K ι : Type} [Field k] [Field K] [Algebra k K]

variable {s : ℕ} (F : IntermediateField k K)
    (A : ι → Matrix (Fin 2) (Fin 2) K) (B : Fin s → ι → Matrix (Fin 2) (Fin 2) K)
    (memB : ∀ r d i j, B r d i j ∈ F)
    (spanA : Submodule.span K (Set.range A) = (⊤ : Submodule K (Matrix (Fin 2) (Fin 2) K)))
    (X : Fin s → Matrix (Fin 2) (Fin 2) K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * A d = B r d * X r)
    (pick : Fin (3*s) → Fin s × Fin 2 × Fin 2)
    (free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2))

include A B memB spanA X detX intertwine pick free in
theorem cmReferenceLower (memA : ∀ d i j, A d i j ∈ F) :
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F := by
  have h := cmReferenceRank F _ (fun u =>
    cmReferenceDescent F A (B (pick u).1) memA (memB _) spanA (X _) (detX _)
      (intertwine _) (pick u).2.1 (pick u).2.2) free
  simpa using h

include A B memB spanA X detX intertwine pick free in
theorem cmReferenceGeneral (J : Matrix (Fin 2) (Fin 2) K) {a b q : K}
    (hab : a ≠ b) (swap : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0) (hs : J * J = q • (1 : Matrix (Fin 2) (Fin 2) K))
    (generated : ∀ d, A d ∈ Subring.closure (insert J
      (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set (Matrix (Fin 2) (Fin 2) K)))) :
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F + 1 := by
  apply cmReferenceCost F (J 0 1)
  exact cmReferenceLower _ A B (fun r d i j =>
    (show F ≤ F ⊔ IntermediateField.adjoin k {J 0 1} from le_sup_left) (memB r d i j))
    spanA X detX intertwine pick free (cmReferenceGenerator F J hab swap hq hn hs A generated)

include A B memB spanA X detX intertwine pick free in
theorem cmReferenceConditional {Z : Type} (realize : Z → Matrix (Fin 2) (Fin 2) K)
    (disputedAF : ∀ z : Z, ∀ ξ : Matrix (Fin 2) (Fin 2) k,
      (∑ i, ∑ j, algebraMap k K (ξ i j) * realize z i j) ∈ (⊥ : IntermediateField k K))
    (cycle : ι → Z) (compat : ∀ d, A d = realize (cycle d)) :
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F :=
  cmReferenceLower F A B memB spanA X detX intertwine pick free
    (fun d i j => (show (⊥ : IntermediateField k K) ≤ F from bot_le)
      (cmReferenceAF k realize disputedAF cycle A compat d i j))

#print axioms cmReferenceGeneral
#print axioms cmReferenceConditional
end Q484.JointCrystal


