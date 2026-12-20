import Q484.JointCrystal.CMReferenceJoint
import Q484.JointCrystal.CMReferenceIndex
import Q484.Crystal.DefectCovariance
import Q484.Crystal.DefectFormula

namespace Q484.JointCrystal
open Q484.Crystal
variable {K α ι : Type} [Field K]


structure CMFrame (k : Type) [Field k] [Algebra k K]
    (M : α → ι → (Matrix (Fin 2) (Fin 2) K)) (s : Finset α) where
  e : Fin s.card ≃ ↥s
  A : ι → (Matrix (Fin 2) (Fin 2) K)
  spanA : Submodule.span K (Set.range A) = ⊤
  X : Fin s.card → (Matrix (Fin 2) (Fin 2) K)
  detX : ∀ r, (X r).det = 1
  intertwine : ∀ r d, X r * A d = M (e r) d * X r
  pick : Fin (3*s.card) → Fin s.card × Fin 2 × Fin 2
  free : AlgebraicIndependent k (fun u => X (pick u).1 (pick u).2.1 (pick u).2.2)
  P : Fin s.card → (Matrix (Fin 2) (Fin 2) K)
  hd : ∀ r, (P r).det ≠ 0
  U : Fin s.card → ι → (Matrix (Fin 2) (Fin 2) K)
  ha : ∀ r d i j, U r d i j ∈ Set.range (algebraMap k K)
  he : ∀ r d, P r * M (e r) d = U r d * P r

variable {k : Type} [Field k] [Algebra k K] {M : α → ι → (Matrix (Fin 2) (Fin 2) K)} {s : Finset α}
def CMFrame.generator (f : CMFrame k M s) : Prop :=
  ∃ (J : (Matrix (Fin 2) (Fin 2) K)) (a b q : K), a ≠ b ∧ J * !![a, 0; 0, b] = !![b, 0; 0, a] * J ∧
    q ∈ (⊥ : IntermediateField k K) ∧ q ≠ 0 ∧ J * J = q • (1 : (Matrix (Fin 2) (Fin 2) K)) ∧
    ∀ d : ι, f.A d ∈ Subring.closure (insert J
      (cmMatrices (⊥ : IntermediateField k K).toSubfield : Set (Matrix (Fin 2) (Fin 2) K)))

theorem cmFrameBounds (frames : ∀ t, CMFrame k M t)
    (gen : ∀ t, (frames t).generator) : periodBounds k (endoEntries M) := by
  intro t
  let f := frames t
  obtain ⟨J,a,b,q,hab,swap,hq,hn,hs,generated⟩ := gen t
  rw [cmReferenceIndex k M t f.e]
  exact (cmJointBounds f.A (fun r => M (f.e r)) f.spanA f.X f.detX f.intertwine
    f.pick f.free f.P f.hd f.U f.ha f.he J hab swap hq hn hs generated).symm

theorem cmFrameConditional (f : CMFrame k M s) {Z : Type} (realize : Z → (Matrix (Fin 2) (Fin 2) K))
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


