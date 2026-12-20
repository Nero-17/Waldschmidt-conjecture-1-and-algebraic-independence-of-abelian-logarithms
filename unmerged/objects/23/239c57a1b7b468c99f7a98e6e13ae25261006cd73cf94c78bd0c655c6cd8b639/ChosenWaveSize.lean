import Q484.CompareFull.PrincipalDimension
import Q484.Scales.CoordinateDyadic
namespace Q484.CompareFull
open Q484.TraceNext
open Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

noncomputable def chosenDataEquiv (H n N s : ℕ) :
    Fin (Fintype.card (sliceData H n N s)) ≃ sliceData H n N s :=
  (Fintype.equivFin _).symm

theorem chosenWaveSize {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let H₀ := Fintype.card (JetIndex (F₁ᶜ).card J × (((P₁ → ZMod N) × W₀) × I₁))
    let steps := gridS k m
    0 < H₀ ∧ 0 < total ∧ Fintype.card X ≤ 2^(auxU k m/2) ∧
    0 < total*steps ∧ total ≤ d^k*B^k ∧ Nonempty (sliceData H₀ total N steps) ∧
    ((total*steps:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N steps)) ≤ (auxU k m:ℝ)/2 := by
  filter_upwards [principalDimension scale hk hd, paperSlice scale hk hd,
    scale.coordinate_dyadic (by omega : 0 < k) (by decide : 0 < 1)] with i dim slice dy
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG hs hq W₀ I₁ Y₁ T₁ X₀ H₀ steps
  obtain ⟨hH, hn, hcard, _⟩ := dim S qG hs hq
  have hsteps : 0 < steps := by simpa only [one_mul] using dy.2.2.1
  have hf : F₁.card = B^k := by
    simp only [F₁, α, β, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
      Fintype.card_fin]
  have hslice : 0 < Fintype.card (sliceData H₀ total N steps) ∧
      ((total*steps:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H₀ total N steps)) ≤
        (auxU k m:ℝ)/2 := slice
  exact ⟨hH,hn,hcard,Nat.mul_pos hn hsteps,by unfold total; rw [hf],
    Fintype.card_pos_iff.mp hslice.1,hslice.2⟩
#print axioms chosenWaveSize
end Q484.CompareFull

