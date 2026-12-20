import Q484.CompareFull.LocalModelEval
import Q484.HeightFull.ReceiveSignedSite

namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem singleChartBound {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (w : (Fin k → Fin d) → MvPolynomial Vars K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (τ : K →+* ℂ) {I₁ J₁ : Type} (row col : J₁ → I₁) (scale : ℕ)
    (idx : Vars → Option (MarkIndex I₁ J₁)) {L : ℕ} (i : MarkParam I₁ J₁ → Fin L)
    {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u a b, ‖τ (eval (fun j => gridNode K (i j))
      (chartSubstitution row col scale idx (left r u a b)))‖ ≤ B)
    (hright : ∀ t a b, ‖τ (jetRight χ q full J J₀
      (movingDirection β (fun v => eval (fun j => gridNode K (i j))
        (chartSubstitution row col scale idx (w v)))) ζ P m t a b)‖ ≤ B)
    (l : SingleAlphabet (Fin k × β) d m)
    (a b : Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    ‖τ (eval (fun j => gridNode K (i j)) (chartSubstitution row col scale idx
      (modelReplacement P full m J J₀ left w χ ζ q l a b)))‖ ≤ B := by
  simp only [signedSite_eval] at hleft hright ⊢
  have he := modelReplacement_eval P full m J J₀ left w χ ζ q
    (fun j => (signedSite row col scale idx i j : K)) l
  have hx := congrFun (congrFun he a) b
  simp only [Matrix.map_apply] at hx
  rw [hx]
  cases l with
  | inl p =>
    simp only [singleLetters, Sum.elim_inl, fieldOriginalShift, Matrix.of_apply, Matrix.map_apply]
    split_ifs
    · exact hleft _ _ _ _
    all_goals simpa using hB
  | inr t => exact hright t a b

end Q484.CompareFull
