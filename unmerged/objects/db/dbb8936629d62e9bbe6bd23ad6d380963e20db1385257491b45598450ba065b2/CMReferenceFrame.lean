import Q484.JointCrystal.CMReferenceJoint
import Q484.JointCrystal.CMReferenceIndex
import Q484.Crystal.DefectCovariance
import Q484.Crystal.DefectFormula

namespace Q484.JointCrystal
open Q484.Crystal
variable {k K α ι : Type} [Field k] [Field K] [Algebra k K]
local notation "M₂" => Matrix (Fin 2) (Fin 2) K

structure CMFrame (k : Type) [Field k] [Algebra k K]
    (M : α → ι → M₂) (s : Finset α) where
  e : Fin s.card ≃ ↥s
  A : ι → M₂
  spanA : Submodule.span K (Set.range A) = ⊤
  X : Fin s.card → M₂
  detX : ∀ r, (X r).det = 1
  intertwine : ∀ r d, X r * A d = M (e r) d * X r
  pick : Fin (3*s.card) → Fin s.card × Fin 2 × Fin 2
  free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2)
  P : Fin s.card → M₂
  hd : ∀ r, (P r).det ≠ 0
  U : Fin s.card → ι → M₂
  ha : ∀ r d i j, U r d i j ∈ Set.range (algebraMap k K)
  he : ∀ r d, P r * M (e r) d = U r d * P r

variable {M : α → ι → M₂} {s : Finset α}
def CMFrame.generator (f : CMFrame k M s) : Prop :=
  ∃ (J : M₂) (a b q : K), a ≠ b ∧ J * !![a, 0; 0, b] = !![b, 0; 0, a] * J ∧
    q ∈ (⊥ : IntermediateField k K) ∧ q ≠ 0 ∧ J * J = q • (1 : M₂) ∧
    ∀ d : ι, f.A d ∈ Subring.closure (insert J
      (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set M₂))

theorem cmFrameBounds (frames : ∀ t, CMFrame k M t)
    (gen : ∀ t, (frames t).generator) : periodBounds k (endoEntries M) := by
  intro t
  let f := frames t
  obtain ⟨J,a,b,q,hab,swap,hq,hn,hs,generated⟩ := gen t
  rw [cmReferenceIndex k M t f.e]
  exact (cmJointBounds f.A (fun r => M (f.e r)) f.spanA f.X f.detX f.intertwine
    f.pick f.free f.P f.hd f.U f.ha f.he J hab swap hq hn hs generated).symm

theorem cmFrameConditional (f : CMFrame k M s) {Z : Type} (realize : Z → M₂)
    (disputedAF : ∀ z : Z, ∀ ξ : Matrix (Fin 2) (Fin 2) k,
      (∑ i, ∑ j, algebraMap k K (ξ i j) * realize z i j) ∈ (⊥ : IntermediateField k K))
    (cycle : ι → Z) (compat : ∀ d : ι, f.A d = realize (cycle d)) :
    Algebra.trdeg k (periodField k (endoEntries M) s) = ((3*s.card : ℕ) : Cardinal) := by
  rw [cmReferenceIndex k M s f.e]
  exact cmJointConditional f.A (fun r => M (f.e r)) f.spanA f.X f.detX f.intertwine
    f.pick f.free f.P f.hd f.U f.ha f.he realize disputedAF cycle compat

#print axioms cmFrameBounds
#print axioms cmFrameConditional
end Q484.JointCrystal

