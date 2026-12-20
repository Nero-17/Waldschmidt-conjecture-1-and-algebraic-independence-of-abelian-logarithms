import Q484.Tensor.LocalPath

import Q484.CompareFull.LocalModelEval
import Q484.General.MovingGlobalMap
namespace Q484.CompareFull
open Q484.Tensor
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

theorem chosenLeftPair {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (h₀ : (Fin k → Fin d) → K)
    {F : Type} [NormedField F] (embed : K →+* F) (point : Vars → F)
    {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hleft : ∀ r u i j, localPair B ε (embed (left₀ r u i j))
      (MvPolynomial.eval point (MvPolynomial.map embed (left r u i j))))
    (p : (Fin k × β) × BoundedFrequency d m)
    (a b : Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    localPair B ε (embed (singleLetters (RetainedBox full m J) (Subtype P) left₀
      (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m) (.inl p) a b))
      (MvPolynomial.eval point (MvPolynomial.map embed
        (modelReplacement P full m J J₀ left w χ ζ q (.inl p) a b))) := by
  simp only [singleLetters, Sum.elim_inl, fieldOriginalShift,
    modelReplacement, Matrix.of_apply]
  split_ifs
  · exact hleft _ _ _ _
  all_goals simp [localPair,hB,hε]

#print axioms chosenLeftPair
end
end Q484.CompareFull

