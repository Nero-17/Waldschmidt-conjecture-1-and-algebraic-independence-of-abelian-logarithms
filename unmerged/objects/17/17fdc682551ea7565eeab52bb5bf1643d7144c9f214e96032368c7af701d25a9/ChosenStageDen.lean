import Q484.HeightFull.ChosenMeasuredDen
import Q484.SignedFull.DirectJetRightBudget
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical NumberField
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem chosenStageDen {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) :
    ∀ᶠ i in atTop,
    let m := seq i
    let β := Fin ⌈X m^3⌉₊
    let N := m ^ k
    let R := smoothR m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := J+full.card*(m-1)
    ∀ [NeZero N] [Nonempty β],
    let G := Multiplicative (Fin d → ZMod N)
    let w := Fintype.card (Fin k × β → G)
    let den := ((w * T.factorial : ℕ):ℝ)
    let small := (m:ℝ)*R^(129:ℝ)
    (∀ M : ℝ, small ≤ M → den ≤ (2:ℝ)^M) ∧
    Real.log den ≤ small * Real.log 2 ∧
    (∀ M : ℝ, (m:ℝ)*R^25 ≤ M → den ≤ (2:ℝ)^M) ∧
    Real.log den ≤ (m:ℝ)*R^25 * Real.log 2 := by
  filter_upwards [jetRightBudget scale hk hd (c₀:=1) (by decide) 0 0,
    markedJetCost scale hk hd (c₀:=1) (by decide)] with i h₁ h₂
  intro m β N R J P₁ full T nz nb G w den small
  let q : Fin k × β → G → Fin d → ZMod N := fun _ g => g.toAdd
  have hq : ∀ r, Function.Bijective (q r) := fun _ =>
    ⟨fun _ _ h => h, fun a => ⟨Multiplicative.ofAdd a,rfl⟩⟩
  have hd₁ : Real.log den ≤ small * Real.log 2 := by
    have e := (h₁ q hq (b:=0) le_rfl (by positivity)).2
    simpa only [one_pow,mul_one,Nat.zero_add,Nat.cast_ofNat] using e
  have hd₂ : Real.log den ≤ (m:ℝ)*R^25 * Real.log 2 := by
    have e := (h₂ (K:=ℚ) q hq).2
    rw [normalizedLogNorm_natCast] at e
    simpa only [one_pow,mul_one] using e
  have hpos : 0 < den := by
    have hw : 0 < w := Fintype.card_pos
    unfold den
    positivity
  have le (s : ℝ) (h : Real.log den ≤ s * Real.log 2) (M : ℝ) (hM : s ≤ M) :
      den ≤ (2:ℝ)^M := by
    rw [← Real.log_le_log_iff hpos (by positivity : (0:ℝ)<2^M),Real.log_rpow (by norm_num : (0:ℝ)<2)]
    exact h.trans (mul_le_mul_of_nonneg_right hM (Real.log_pos (by norm_num)).le)
  exact ⟨le _ hd₁,hd₁,le _ hd₂,hd₂⟩
#print axioms chosenStageDen
end Q484.CompareFull
