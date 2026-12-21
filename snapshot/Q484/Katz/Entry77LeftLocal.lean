import Q484.SignedFull.SinglePair
namespace Q484.Katz
open Q484.Tensor Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open scoped Classical
noncomputable section
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option Elab.async false

variable {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
local notation "R" => (Fin k × β)
local notation "Rows" => (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀)))

variable (left₀ : (Fin k × β) → BoundedFrequency d m → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) K)
    (right : UnitSign → Matrix (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) (Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) K)
    {F : Type} [NormedField F] (embed : K →+* F)

theorem entry77RawNorm {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u i j, ‖embed (left₀ r u i j)‖ ≤ B)
    (hright : ∀ t i j, ‖embed (right t i j)‖ ≤ B)
    (l : SingleAlphabet R d m) (i j : Rows) :
    ‖embed (singleLetters (RetainedBox full m J) (Subtype P) left₀ right l i j)‖ ≤ B := by
  cases l with
  | inr t => exact hright t i j
  | inl p =>
    simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, Matrix.of_apply]
    split_ifs
    · exact hleft _ _ _ _
    all_goals simp [hB]

theorem entry77LeftLocal (point : Vars → F) {B ε : ℝ} (hB : 0 ≤ B) (hε : 0 ≤ ε)
    (hleft : ∀ r u i j, localPair B ε (embed (left₀ r u i j))
      (MvPolynomial.eval point (MvPolynomial.map embed (left r u i j))))
    (p : R × BoundedFrequency d m) (i j : Rows) :
    localPair B ε (embed (singleLetters (RetainedBox full m J) (Subtype P) left₀ right (.inl p) i j))
      (MvPolynomial.eval point (MvPolynomial.map embed
        (modelReplacement P full m J J₀ left w χ ζ q (.inl p) i j))) := by
  simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, modelReplacement, Matrix.of_apply]
  split_ifs
  · exact hleft _ _ _ _
  all_goals simp [localPair,hB,hε]

#print axioms entry77RawNorm
#print axioms entry77LeftLocal
end
end Q484.Katz

