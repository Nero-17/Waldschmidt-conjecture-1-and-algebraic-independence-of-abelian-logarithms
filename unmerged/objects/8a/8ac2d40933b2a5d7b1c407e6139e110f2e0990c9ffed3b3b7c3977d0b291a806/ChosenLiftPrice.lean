import Q484.HeightFull.ChosenMeasuredBudget
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Q484.MovingCompare Q484.Local Filter
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem chosenLiftPrice {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (hc₀ : 0 < c₀)
    (eF p : ℕ) (hp : 1 < p) (BF : ℝ) {a cA : ℝ} (ha : 43 ≤ a) (hA : a+1 ≤ cA) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let N := m ^ k
    let R := smoothR m
    let P₀ := (m:ℝ)*(deg i:ℝ)^(2*exponent d k)
    let L := P₀*R^(a-1)
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := J+full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N) (_hq : ∀ r, Function.Bijective (q r))
      (F : Type) [Field F] [NumberField F],
      (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ BF*(m:ℝ)^eF →
      ∀ {M P costU polyCost polyArch : ℝ}, (m:ℝ)*R^25 ≤ M → M ≤ L → P ≤ L →
      costU + 2*polyCost ≤ L → polyArch ≤ L →
      let Y := JetIndex d (jetOrder m) × G
      let e := ⌈M / (Real.log p / Real.log 2)⌉₊
      let l := 2*e + ⌈40*P / (Real.log p / Real.log 2)⌉₊ + 1
      let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^l / (p:ℝ)^e)^2
      let costLift := 2 * (e:ℝ) * Real.log p + Real.log (max 1 archLift)
      let w := Fintype.card (Fin k × β → G)
      let small := Real.log ((w*T.factorial : ℕ):ℝ) / Real.log 2
      ((w*T.factorial : ℕ):ℝ) ≤ (2:ℝ)^M ∧
      Real.log ((w*T.factorial : ℕ):ℝ) ≤ small * Real.log 2 ∧
      (2:ℝ)^polyArch + archLift ≤ (2:ℝ)^(P₀*R^a) ∧
      ∀ {den : Ideal (𝓞 F)}, normalizedLogNorm den ≤
        costU + (2*polyCost + costLift + Real.log 2) +
          (small * Real.log 2 + T * Real.log (c₀:ℝ)) →
        normalizedLogNorm den / Real.log 2 ≤ P₀*R^cA := by
  filter_upwards [chosenMeasuredBudget scale hk hd hc₀ eF p hp BF ha hA] with i budget
  intro m β N R P₀ L J P₁ full T nz nb G _ _ q hq F _ _ hfield M P costU polyCost polyArch hM hML hP hc harch
  intro Y e l archLift costLift w small
  obtain ⟨hw,hs,hb,hdn⟩ := budget q hq F hfield hM hML hP hc
  exact ⟨hw,hs,(add_le_add (Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) harch) (le_refl archLift)).trans hb,hdn⟩
#print axioms chosenLiftPrice
end Q484.CompareFull
