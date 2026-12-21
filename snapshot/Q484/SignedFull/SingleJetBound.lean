import Q484.CompareFull.JetDen
import Q484.CompareFull.MovingHeight
import Q484.CompareFull.LocalModelEval

namespace Q484.CompareFull
open Q484.Compression Q484.Corners Q484.General Q484.Smooth Q484.PositiveSection
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option maxHeartbeats 8000000

theorem singleJetBound {k d N : ℕ} [NeZero N] {β G K : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)))
    (J J₀ : ℕ) (h₀ : (Fin k → Fin d) → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [DecidableEq (Subtype P)] (m : ℕ) {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hb : 1 ≤ b) (hall : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b) :
    ∀ a (ψ : K →+* ℂ) i j,
      ‖ψ (jetRight χ q full J J₀ (movingDirection β h₀) ζ P m a i j)‖ ≤
        (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ (J + full.card * (m-1)) := by
  have hd (ψ : K →+* ℂ) : ∀ i j, ‖ψ (movingDirection β h₀ i j)‖ ≤ b :=
    movingDirectionEntry β h₀ (fun x => ‖ψ x‖ ≤ b)
      (by simpa using zero_le_one.trans hb) (by simpa using hb) (hall ψ)
  exact (jetDen (c₀ := 0) χ q full J J₀ (movingDirection β h₀) ζ P m hχ hroot
    (by intros; simp) hd (zero_le_one.trans hb)).2

#print axioms singleJetBound

theorem singleJetBound_eval {k d N : ℕ} [NeZero N] {β G K Vars : Type}
    [Fintype β] [DecidableEq β] [Group G] [Fintype G] [DecidableEq G]
    [Field K] [NumberField K]
    (χ : Fin k × β → G → G →* Kˣ) (q : Fin k × β → G → Fin d → ZMod N)
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)))
    (J J₀ : ℕ) (h₀ : (Fin k → Fin d) → K) (ζ : K)
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)] (m : ℕ) {b : ℝ}
    (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hb : 1 ≤ b) (hall : ∀ ψ : K →+* ℂ, ∀ i, ‖ψ (h₀ i)‖ ≤ b)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (y : Vars → K) (a : UnitSign) (ψ : K →+* ℂ) (i j) :
    ‖ψ (MvPolynomial.eval y (modelReplacement P full m J J₀ left
      (fun i => MvPolynomial.C (h₀ i)) χ ζ q (.inr a) i j))‖ ≤
        (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) : ℝ) *
          b * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ (J + full.card * (m-1)) := by
  have he := congrArg (fun M => M i j) (modelReplacement_eval P full m J J₀ left
    (fun i => MvPolynomial.C (h₀ i)) χ ζ q y (.inr a))
  simp only [Matrix.map_apply, singleLetters, Sum.elim_inr, MvPolynomial.eval_C] at he
  rw [he]
  exact singleJetBound χ q full J J₀ h₀ ζ P m hχ hroot hb hall a ψ i j

#print axioms singleJetBound_eval
end Q484.CompareFull
