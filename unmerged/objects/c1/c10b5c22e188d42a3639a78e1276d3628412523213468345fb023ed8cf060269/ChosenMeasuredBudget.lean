import Q484.HeightFull.ChosenMeasuredDen
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Q484.MovingCompare Q484.Local Filter
open scoped Classical NumberField
set_option maxHeartbeats 2400000
set_option synthInstance.maxSize 8192
set_option backward.isDefEq.respectTransparency true

theorem chosenMeasuredBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
      ∀ {M P costU polyCost : ℝ}, (m:ℝ)*R^25 ≤ M → M ≤ L → P ≤ L →
      costU + 2*polyCost ≤ L →
      let Y := JetIndex d (jetOrder m) × G
      let e := ⌈M / (Real.log p / Real.log 2)⌉₊
      let l := 2*e + ⌈40*P / (Real.log p / Real.log 2)⌉₊ + 1
      let archLift := (Fintype.card Y : ℝ) * (Real.exp (ballThreshold F) * (p:ℝ)^l / (p:ℝ)^e)^2
      let costLift := 2 * (e:ℝ) * Real.log p + Real.log (max 1 archLift)
      let w := Fintype.card (Fin k × β → G)
      let small := Real.log ((w*T.factorial : ℕ):ℝ) / Real.log 2
      ((w*T.factorial : ℕ):ℝ) ≤ (2:ℝ)^M ∧
      Real.log ((w*T.factorial : ℕ):ℝ) ≤ small * Real.log 2 ∧
      (2:ℝ)^L + archLift ≤ (2:ℝ)^(P₀*R^a) ∧
      ∀ {den : Ideal (𝓞 F)}, normalizedLogNorm den ≤
        costU + (2*polyCost + costLift + Real.log 2) +
          (small * Real.log 2 + T * Real.log (c₀:ℝ)) →
        normalizedLogNorm den / Real.log 2 ≤ P₀*R^cA := by
  filter_upwards [markedJetCost scale hk hd hc₀, receiveLiftScale scale hk hd (eF+1) p ha,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    scale.m_top.eventually (eventually_ge_atTop ⌈BF⌉₊),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i hj hs hr hm hδ
  intro m β N R P₀ L J P₁ full T nz nb G _ _ q hq F _ _ hfield M P costU polyCost hM hML hP hc
  intro Y e l archLift costLift w small
  have hF : (Module.finrank ℚ F:ℝ) + Q484.Division.rootDiscr F ≤ (m:ℝ)^(eF+1) := by
    rw [pow_succ,mul_comm]
    exact hfield.trans (mul_le_mul_of_nonneg_right
      ((Nat.le_ceil BF).trans (Nat.cast_le.mpr hm)) (by positivity))
  obtain ⟨hL,ht,hi,_,hb⟩ := hs q hq F hF
  have b := receiveLiftCost hp hL hML ht hi hP hc hb
  have hj' := (hj (K:=ℚ) q hq).2
  rw [normalizedLogNorm_natCast] at hj'
  have hw : 0 < w := Fintype.card_pos
  obtain ⟨h₁,h₂,h₃⟩ := chosenMeasuredDen (T:=T) hc₀ hw hj' hM
  refine ⟨h₁,h₂,b.2,?_⟩
  intro den hden
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 := zero_lt_one.trans_le hr1
  have h₀ : (m:ℝ) ≤ P₀ := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hδ) (by unfold exponent; positivity))
  have hn := (Nat.cast_nonneg m (α:=ℝ)).trans h₀
  have hsmall : (m:ℝ)*R^25 ≤ P₀*R^a := by
    rw [← Real.rpow_natCast R 25]
    exact mul_le_mul h₀ (Real.rpow_le_rpow_of_exponent_le hr1 (by norm_num; linarith))
      (by positivity) hn
  have hsum : P₀*R^a + P₀*R^a ≤ P₀*R^cA := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left
      (Real.rpow_le_rpow_of_exponent_le hr1 hA) hn)
    rw [Real.rpow_add_one hr0.ne',← mul_assoc,← mul_two]
    exact mul_le_mul_of_nonneg_left hr2 (by positivity)
  have hl := Real.log_pos (by norm_num : (1:ℝ)<2)
  have hcost : costU + 2*polyCost + costLift + Real.log 2 ≤ P₀*R^a*Real.log 2 := b.1
  rw [div_le_iff₀ hl]
  apply hden.trans
  linarith only [hcost,h₃,mul_le_mul_of_nonneg_right hsmall hl.le,
    mul_le_mul_of_nonneg_right hsum hl.le]
#print axioms chosenMeasuredBudget
end Q484.CompareFull
