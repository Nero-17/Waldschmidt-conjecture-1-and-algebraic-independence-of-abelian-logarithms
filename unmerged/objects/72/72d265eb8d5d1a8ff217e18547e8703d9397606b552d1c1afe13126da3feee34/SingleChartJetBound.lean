import Q484.SignedFull.SingleJetBound
import Q484.SignedFull.SingleChartBound
namespace Q484.CompareFull
open Q484.Corners Q484.Compression Q484.General Q484.Smooth Q484.TraceNext
open Q484.HeightGrid Q484.Crystal Q484.Criterion Q484.Signed Q484.Height MvPolynomial
open scoped Classical
set_option maxHeartbeats 8000000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem singleChartJetBound {k d N : ℕ} [NeZero N] {β G K Vars : Type} [Fintype β] [DecidableEq β]
    [Field K] [NumberField K] [Group G] [Fintype G] [DecidableEq G]
    (P : (↥(allSelections (Fin k) (β × Fin d)) → ZMod N) → Prop)
    [Fintype (Subtype P)] [DecidableEq (Subtype P)]
    (full : Finset (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β))) (m J J₀ : ℕ)
    (left : (Fin k × β) → BoundedFrequency d m →
      Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) (MvPolynomial Vars K))
    (h₀ : (Fin k → Fin d) → K)
    (χ : (Fin k × β) → G → G →* Kˣ) (ζ : K) (q : (Fin k × β) → G → Fin d → ZMod N)
    (τ : K →+* ℂ) {I₁ J₁ : Type} (row col : J₁ → I₁) (scale : ℕ)
    (idx : Vars → Option (MarkIndex I₁ J₁)) {L : ℕ} (i : MarkParam I₁ J₁ → Fin L)
    {B : ℝ} (hB : 0 ≤ B)
    (hleft : ∀ r u a b, ‖τ (eval (fun j => gridNode K (i j))
      (chartSubstitution row col scale idx (left r u a b)))‖ ≤ B)
    {b₀ : ℝ} (hχ : ∀ r, Function.Injective (χ r)) (hroot : ζ ^ N = 1)
    (hb : 1 ≤ b₀) (hall : ∀ ψ : K →+* ℂ, ∀ v, ‖ψ (h₀ v)‖ ≤ b₀)
    (hjet : (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
          (Fintype.card (↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ) ⊕ (Fin k → β)) : ℝ) *
          b₀ * (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ (J + full.card * (m-1)) ≤ B)
    (l : SingleAlphabet (Fin k × β) d m)
    (a b : Subtype P × ((RetainedBox full m J × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))) :
    ‖τ (eval (fun j => gridNode K (i j)) (chartSubstitution row col scale idx
      (modelReplacement P full m J J₀ left (fun v => C (h₀ v)) χ ζ q l a b)))‖ ≤ B := by
  refine singleChartBound P full m J J₀ left (fun v => C (h₀ v)) χ ζ q τ
    row col scale idx i hB hleft ?_ l a b
  intro t x y
  simp only [signedSite_eval, eval_C]
  exact (singleJetBound χ q full J J₀ h₀ ζ P m hχ hroot hb hall t τ x y).trans hjet

#print axioms singleChartJetBound
end Q484.CompareFull
