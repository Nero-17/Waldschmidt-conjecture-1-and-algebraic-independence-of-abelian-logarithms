import Q484.JointCrystal.CMReferenceUnion
import Q484.JointCrystal.CMReferenceHodge
import Q484.JointCrystal.CMReferenceLower
namespace Q484.JointCrystal
open Q484.Crystal
variable {k K ι : Type} [Field k] [Field K] [Algebra k K] {s : ℕ}
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

section
variable (k : Type) [Field k] [Algebra k K]
theorem cmFamilyUpper {s : ℕ} (B : Fin s → M₂) (hd : ∀ r, (B r).det ≠ 0)
    (A X : Fin s → ι → M₂)
    (ha : ∀ r d i j, A r d i j ∈ Set.range (algebraMap k K))
    (he : ∀ r d, B r * X r d = A r d * B r) :
    Algebra.trdeg k ↥(⨆ r, cmOperatorField k (X r)) ≤ ((3*s : ℕ) : Cardinal) :=
  cmReferenceUnion _ (fun r => (cmOperatorUpper k (B r) (hd r) (A r) (X r) (ha r) (he r)).1)

end
theorem cmFamilyMem (k : Type) [Field k] [Algebra k K] (B : Fin s → ι → M₂)
    (r : Fin s) (d : ι) (i j : Fin 2) :
    B r d i j ∈ ⨆ t, cmOperatorField k (B t) := by
  apply (show cmOperatorField k (B r) ≤ ⨆ t, cmOperatorField k (B t) from
    le_iSup (fun t => cmOperatorField k (B t)) r)
  exact IntermediateField.subset_adjoin k _ ⟨(d,i,j),rfl⟩

variable (A : ι → Matrix (Fin 2) (Fin 2) K) (B : Fin s → ι → Matrix (Fin 2) (Fin 2) K)
    (spanA : Submodule.span K (Set.range A) = (⊤ : Submodule K (Matrix (Fin 2) (Fin 2) K)))
    (X : Fin s → Matrix (Fin 2) (Fin 2) K) (detX : ∀ r, (X r).det = 1)
    (intertwine : ∀ r d, X r * A d = B r d * X r)
    (pick : Fin (3*s) → Fin s × Fin 2 × Fin 2)
    (free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2))
    (P : Fin s → Matrix (Fin 2) (Fin 2) K) (hd : ∀ r, (P r).det ≠ 0)
    (U : Fin s → ι → Matrix (Fin 2) (Fin 2) K)
    (ha : ∀ r d i j, U r d i j ∈ Set.range (algebraMap k K))
    (he : ∀ r d, P r * B r d = U r d * P r)

include A B spanA X detX intertwine pick free P hd U ha he in
theorem cmJointBounds (J : M₂) {a b q : K}
    (hab : a ≠ b) (swap : J * !![a, 0; 0, b] = !![b, 0; 0, a] * J)
    (hq : q ∈ (⊥ : IntermediateField k K)) (hn : q ≠ 0) (hs : J * J = q • (1 : M₂))
    (generated : ∀ d, A d ∈ Subring.closure (insert J
      (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set M₂))) :
    let F := ⨆ r, cmOperatorField k (B r)
    ((3*s : ℕ) : Cardinal) ≤ Algebra.trdeg k F + 1 ∧
    Algebra.trdeg k F ≤ ((3*s : ℕ) : Cardinal) :=
  ⟨cmReferenceGeneral _ A B (cmFamilyMem k B) spanA X detX intertwine pick free J
    hab swap hq hn hs generated, cmFamilyUpper k P hd U B ha he⟩

include A B spanA X detX intertwine pick free P hd U ha he in
theorem cmJointConditional {Z : Type} (realize : Z → M₂)
    (disputedAF : ∀ z : Z, ∀ ξ : Matrix (Fin 2) (Fin 2) k,
      (∑ i, ∑ j, algebraMap k K (ξ i j) * realize z i j) ∈ (⊥ : IntermediateField k K))
    (cycle : ι → Z) (compat : ∀ d, A d = realize (cycle d)) :
    Algebra.trdeg k ↥(⨆ r, cmOperatorField k (B r)) = ((3*s : ℕ) : Cardinal) :=
  le_antisymm (cmFamilyUpper k P hd U B ha he)
    (cmReferenceConditional _ A B (cmFamilyMem k B) spanA X detX intertwine pick free
      realize disputedAF cycle compat)

#print axioms cmJointBounds
#print axioms cmJointConditional
end Q484.JointCrystal

