import Q484.HeightFull.ChosenWaveBasis
import Q484.CompareFull.PrincipalRow
open Q484.Readout Q484.Main Q484.FourierCut
namespace Q484.CompareFull
open Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

theorem chosenWaveBasisLabels {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {d₀ : ℕ} (hd₀ : 2 ≤ d₀) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let total := d^k*F₁.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N)
      (M₀ : Matrix (Fin d) (Fin d) ℂ) (h : (α → Fin d) → ℂ),
    let H := fun _ : α => M₀
    (∀ [Fintype S], sampledBounds (globalFullTransform H h) m k N S) →
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let I₁ := (Fin slots → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
    let steps := gridS k m
    let κ := α → Fin d
    let F := ↥F₁ → Multiplicative (κ → ZMod N)
    let bound := (2:ℝ)^((m:ℝ)*smoothR m^(d₀-1))
    0 < H₀ ∧ 0 < total ∧ Fintype.card X ≤ 2^(auxU k m/2) ∧
    total*steps+1 ≤ auxU k m ∧
    m * Fintype.card (Multiplicative S) = N^(d^k) ∧
    Nonempty (((P₁ → ZMod N) × (α × β → JetIndex d J₀ × G)) ×
      JetIndex (F₁ᶜ).card J ≃ Fin H₀) ∧
    Nonempty (((Fin k → Fin N) × (W × JetIndex (F₁ᶜ).card J)) ≃ Fin H₀) ∧
    0 < Fintype.card X ∧
    Fintype.card (T₁ × Y₁ × (α × β → JetIndex d J₀ × G)) = Fintype.card X ∧
    0 < total*steps ∧ total ≤ d^k*B^k ∧ Nonempty (sliceData H₀ total N steps) ∧
    ((total*steps:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N steps)) ≤ (auxU k m:ℝ)/2 ∧
    Nonempty (Fin slots ≃ Fin k × β × Fin d) ∧
    bound ≤ (2:ℝ)^((m:ℝ)*smoothR m^d₀) ∧
    ∃ (coord : Fin total ≃ ↥F₁ × κ)
      (f : (Fin total → Fin N) ↪ F) (A : Matrix (↥F₁ → Fin m × Multiplicative S) F ℂ)
      (D : Matrix F (↥F₁ → Fin m × Multiplicative S) ℂ),
      D * A = 1 ∧
      (∀ y i, A y (f i) = ∏ r : ↥F₁, Complex.exp (2 * Real.pi * Complex.I *
        (∑ p, ((i p).val : ZMod N) * globalLabelValue S coord r (y r).2 p).val / N) *
        characterJet m (∑ p, ((i p).val : ℂ) *
          globalDirectionValue H h (Equiv.refl κ) coord r p) (y r).1) ∧
      (∀ y i, ‖A y i‖ ≤ bound) ∧ (∀ i y, ‖D i y‖ ≤ bound) := by
  filter_upwards [chosenWaveBasis scale hk hd hd₀] with i basis
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG M₀ h H hsample hs hq
  have out := basis S qG M₀ h hsample hs hq
  dsimp only at out
  rw [principalRowMap] at out
  exact out
#print axioms chosenWaveBasisLabels
end Q484.CompareFull
