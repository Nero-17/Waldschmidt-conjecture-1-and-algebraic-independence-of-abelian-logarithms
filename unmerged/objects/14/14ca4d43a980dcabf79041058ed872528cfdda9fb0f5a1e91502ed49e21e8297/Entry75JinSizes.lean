import Q484.JointCrystal.Entry75JinRightCost
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
theorem entry75JinSizes {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d c : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hc : 0 < c) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := jetOrder m + full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
      ∀ M : ℝ, (m:ℝ)*R^44 ≤ M →
      let w := Fintype.card (Fin k × β → G)
      let small := Real.log ((w*T.factorial : ℕ):ℝ) / Real.log 2
      ((w*T.factorial : ℕ):ℝ) ≤ (2:ℝ)^M ∧
      Real.log ((w*T.factorial : ℕ):ℝ) ≤ small * Real.log 2 ∧
      (1 + Fintype.card ↥(allSelections (Fin k) (β × Fin d)) *
        (Fintype.card (P₁ ⊕ (Fin k → β)) : ℝ) *
        (1 + ((m * ⌈R⌉₊^(k+65) : ℕ) : ℝ))^Fintype.card (Fin k × β)) ^ T ≤
        (2:ℝ)^((m:ℝ)*R^44) ∧
      small * Real.log 2 + T * Real.log (c:ℝ) ≤ (m:ℝ)*R^44*Real.log 2 := by
  filter_upwards [entry75JinSize scale hk hd hc,
    Q484.PositiveSection.entry75JinRightCost scale hk d] with i size right
  intro m N β R P₁ full T nz nb G _ _ q hq M hM w small
  obtain ⟨h₁,h₂,h₃⟩ := size q hq M hM
  exact ⟨h₁,h₂,right,h₃⟩
#print axioms entry75JinSizes
end Q484.CompareFull
