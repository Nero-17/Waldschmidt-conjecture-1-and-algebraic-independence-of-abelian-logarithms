import Q484.TraceNext.PaperCounts
import Q484.TraceNext.PaperSize

namespace Q484.TraceNext
open Q484.Compression Q484.Scales Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192

theorem actualGridScaleCounts {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) {a : ℝ} (ha : 0 < a)
    (C : ℝ) {z : ℝ} (hz : 41 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R₁ := smoothR m
    let R₀ := 2*R₁
    let α := Fin k
    let β := Fin ⌈X m^3⌉₊
    let N := m^k
    let J := ⌈(m:ℝ)*R₁^20⌉₊
    let P := (m:ℝ)*(deg i)^(2*a)
    let S₁ := allSelections α (β × Fin d)
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    (Fintype.card (P₁ ⊕ (α → β)) : ℝ) ≤ 2^(R₀^z) ∧
    (Fintype.card ↥S₁ : ℝ) ≤ 2^(R₀^z) ∧
    (J:ℝ) ≤ m*R₀^z ∧ (F₁.card:ℝ) ≤ R₀^z ∧
    (∀ B : ℕ, (B:ℝ) ≤ P*R₁^C → ((B^Fintype.card α:ℕ):ℝ) ≤ 2^(R₀^z)) ∧
    (m:ℝ)*R₀^z ≤ ((m^3:ℕ):ℝ) ∧ 12 ≤ R₀^z ∧ 12 ≤ R₀ ∧
    ((N:ℝ)*jetOrder m)^Fintype.card α ≤ (2:ℝ)^(R₀^z) := by
  filter_upwards [paperCounts (floor_scale hm hdeg hr hlg) k hd,
    paperSize hm hdeg hr hlg (show 0 < k by omega) ha C z hz] with i counts size
  intro m R₁ R₀ α β N J P S₁ P₁ F₁
  obtain ⟨hs,hκ,_,_,hf,_⟩ := counts z (by linarith)
  obtain ⟨hP,hj,hpoly,ht,hR₀,hB⟩ := size
  have hα : Fintype.card α = k := Fintype.card_fin k
  refine ⟨hs,hκ,hj,hf,?_,hpoly,ht,hR₀,?_⟩
  · rw [hα]
    exact hB
  · rw [hα]
    exact hP

end Q484.TraceNext
