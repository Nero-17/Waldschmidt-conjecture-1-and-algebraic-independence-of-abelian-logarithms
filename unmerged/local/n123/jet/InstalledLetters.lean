import Q484.TraceNext.SinglePresented
namespace Q484.TraceNext
open Q484.TraceComplex
open Q484.ExtensionsFull
open Q484.Quant Q484.TraceFull Q484.HeightGrid Q484.Upper
open Q484.Criterion Q484.Tensor Q484.Spectral Q484.Smooth Q484.Readout Real
open scoped Classical NumberField
open IsDedekindDomain
set_option maxHeartbeats 14000000
set_option maxRecDepth 8192
open Filter Q484.Scales

open Q484.Perimeter Asymptotics

open Q484.Corners Q484.Compression Q484.General Q484.MovingCompare
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384

theorem singlePresentedInstalledLetters (k₁ d m : ℕ) :
    let α := Fin k₁
    let J := ⌈(m:ℝ)*(smoothR m)^20⌉₊
    let J₀ := jetOrder m
    let N := m^k₁
    let β := Fin ⌈(X m)^3⌉₊
    ∀ {Ξ G : Type} [Group G] [Fintype G] [DecidableEq G] [NeZero N] [Nonempty β]
      (S : AddSubgroup ((α → Fin d) → ZMod N)) (s : Ξ → ℤ),
    let W₀ := (α × β → JetIndex d J₀)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    ∀ (shift : Ξ → Prop) (reg : Ξ → α × β) (localOp : Ξ → Matrix (JetIndex d J₀ × G) (JetIndex d J₀ × G) ℂ) (h : (α → Fin d) → ℂ)
      (qG : α × β → G → Fin d → ZMod N) (χ : α × β → G → G →* ℂˣ),
    let E := expandMatrix (fullSelectionIndices α (β × Fin d)) (fullDirectionMatrix β h)
    let jet := fun a : ℤ => globalBlocks (fun x : Y₁ => globalJet F₁ m J J₀
      (fun i j => (a : ℂ) * E i j) χ (ZMod.stdAddChar (1 : ZMod N) ^ a) qG x.val)
    ∃ Z : Ξ → Matrix X X ℂ,
      (∀ l, shift l → Z l = originalShift T₁ Y₁ (reg l) (localOp l)) ∧
      (∀ l, ¬ shift l → Z l = jet (s l)) ∧
      (∀ l, ¬ shift l → (s l).natAbs ≤ 1 →
        Z l = jet (-1) ∨ Z l = jet 0 ∨ Z l = jet 1) := by
  intro α J J₀ N β Ξ G _ _ _ _ _ S s W₀ P₁ F₁ Y₁ T₁ X shift reg localOp h qG χ E jet
  classical
  refine ⟨fun l => if shift l then originalShift T₁ Y₁ (reg l) (localOp l)
    else jet (s l), ?_, ?_, ?_⟩
  · intro l hl
    exact if_pos hl
  · intro l hl
    exact if_neg hl
  · intro l hl hb
    simp only [if_neg hl]
    have casesSign : s l = -1 ∨ s l = 0 ∨ s l = 1 := by omega
    rcases casesSign with hn | hz | hp
    · exact Or.inl (congrArg jet hn)
    · exact Or.inr (Or.inl (congrArg jet hz))
    · exact Or.inr (Or.inr (congrArg jet hp))

end Q484.TraceNext
