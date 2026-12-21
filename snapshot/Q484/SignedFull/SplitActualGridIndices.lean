import Q484.SignedFull.SplitLocalized
import Q484.Compression.CollapsedEquiv

namespace Q484.CompareFull.Split
open Q484.Compression Q484.Scales Q484.Smooth Q484.Tensor
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem LocalizedLetters.actualGridIndices {k₁ d m : ℕ} {D E : ℝ}
    {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
    {S : AddSubgroup ((Fin k₁ → Fin d) → ZMod (m^k₁))}
    {g : (Matrix (Fin d) (Fin d) (ZMod (m^k₁)))ˣ}
    {direction : (Fin k₁ → Fin d) → ℂ}
    {Ξ F : Type} [Field F] {τ : F →+* ℂ}
    {I : Type} [Fintype I] [DecidableEq I] {letters₀ : Ξ → Matrix I I F}
    {H b N₀ s₀ : ℕ}
    (hlocal : LocalizedLetters D E target power K Cside C S g direction τ I letters₀ H b N₀ s₀)
    (hJ : 0 < jetOrder m) :
    let α := Fin k₁
    let N := m^k₁
    let count := ⌈(X m)^3⌉₊
    let β := Fin count
    let k := k₁*(count*d)
    let W₀ := (α × β → JetIndex d (jetOrder m))
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    (relabelGroup g S).index = m ∧
    Nonempty (((P₁ → ZMod N) × W₀) × (Fin k → Fin N)) ∧ Nonempty ↥F₁ := by
  intro α N count β k W₀ P₁ F₁
  refine hlocal (fun _ _ _ _ _ _ _ _ => (relabelGroup g S).index = m ∧
    Nonempty (((P₁ → ZMod N) × W₀) × (Fin k → Fin N)) ∧ Nonempty ↥F₁) ?_
  intro _ _ _ _ _ _ _ _ _ _ G _ _ _ hN hβ s _ _ _ _ _ _ _ _ κ letters Z hi
  intros
  let j : JetIndex d (jetOrder m) := ⟨fun _ => 0, by simpa [jetDegree] using hJ⟩
  exact ⟨(relabelGroup_index g S).trans hi,
    ⟨((fun _ => 0,fun _ => j),fun _ => ⟨0,NeZero.pos N⟩)⟩,
    ⟨(collapsedEquiv P₁ (α → β)).symm (fun _ => Classical.choice hβ)⟩⟩

end Q484.CompareFull.Split
