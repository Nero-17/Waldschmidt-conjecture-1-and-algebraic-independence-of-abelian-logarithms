import Q484.CompareFull.InstallDimension
import Q484.HeightFull.ChosenWaveSize
namespace Q484.CompareFull
open Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

theorem chosenWaveInstall {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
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
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let I₁ := (Fin slots → Fin N)
    let Smap := S.map (targetEquiv N (Equiv.refl (α → Fin d))).toAddMonoidHom
    let Y₁ := Subtype (allowedLabels β (Smap : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let W := (P₁ → ZMod N) × (W₀ × (Fin (slots-k) → Fin N))
    let steps := gridS k m
    0 < H₀ ∧ 0 < total ∧ Fintype.card X ≤ 2^(auxU k m/2) ∧
    total*steps+1 ≤ auxU k m ∧
    m * Fintype.card (Multiplicative S) = N^(d^k) ∧
    Nonempty (((P₁ → ZMod N) × (α × β → JetIndex d J₀ × G)) ×
      JetIndex (F₁ᶜ).card J ≃ Fin H₀) ∧
    Nonempty (((Fin k → Fin N) × (W × JetIndex (F₁ᶜ).card J)) ≃ Fin H₀) ∧
    Nonempty (Fin total ≃ ↥F₁ × (Fin k → Fin d)) ∧
    0 < Fintype.card X ∧
    Fintype.card (T₁ × Y₁ × (α × β → JetIndex d J₀ × G)) = Fintype.card X ∧
    0 < total*steps ∧ total ≤ d^k*B^k ∧ Nonempty (sliceData H₀ total N steps) ∧
    ((total*steps:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N steps)) ≤ (auxU k m:ℝ)/2 := by
  filter_upwards [installDimension scale hk hd, chosenWaveSize scale hk hd] with i inst dim
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG hs hq W₀ I₁ Smap Y₁ T₁ X H₀ W steps
  obtain ⟨hH,hn,hcard,hwidth,hm,row,col,coord,hpos,hrow⟩ := inst S qG hs hq
  exact ⟨hH,hn,hcard,hwidth,hm,row,col,coord,hpos,hrow,(dim S qG hs hq).2.2.2⟩
#print axioms chosenWaveInstall
end Q484.CompareFull

