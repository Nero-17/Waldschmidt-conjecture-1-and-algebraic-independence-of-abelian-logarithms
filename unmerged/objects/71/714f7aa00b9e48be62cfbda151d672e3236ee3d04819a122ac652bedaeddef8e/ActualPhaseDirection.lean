import Q484.CompareFull.LocalModelEval
import Q484.CompareFull.LocalModel
import Q484.General.MovingGlobal

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem modelReplacement_eval_congr {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (y : Vars → K)
    {V : Type} (z : V → K)
    (other : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial V K))
    (dir : (Fin k → Fin d) → MvPolynomial V K)
    (hl : ∀ r u, (left r u).map (MvPolynomial.eval y) = (other r u).map (MvPolynomial.eval z))
    (hw : ∀ i, MvPolynomial.eval y (w i) = MvPolynomial.eval z (dir i)) :
    (fun a => (modelReplacement P full m J J₀ left w χ ζ q a).map (MvPolynomial.eval y)) =
    (fun a => (modelReplacement P full m J J₀ other dir χ ζ q a).map (MvPolynomial.eval z)) := by
  funext a
  rw [modelReplacement_eval, modelReplacement_eval, funext hw, funext (fun r => funext (hl r))]
theorem modelReplacement_eval_origin {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (y : Vars → K)
    (origin : (Fin k → Fin d) → K)
    (hw : ∀ i, MvPolynomial.eval y (w i) = origin i) :
    (fun a => (modelReplacement P full m J J₀ left w χ ζ q a).map (MvPolynomial.eval y)) =
    (fun a => (modelReplacement P full m J J₀ left (fun i => MvPolynomial.C (origin i)) χ ζ q a).map (MvPolynomial.eval y)) := by
  exact modelReplacement_eval_congr P full m J J₀ left w χ ζ q y y left _ (fun _ _ => rfl)
    (fun i => by rw [hw, MvPolynomial.eval_C])
#print axioms modelReplacement_eval_origin
end
end Q484.CompareFull
