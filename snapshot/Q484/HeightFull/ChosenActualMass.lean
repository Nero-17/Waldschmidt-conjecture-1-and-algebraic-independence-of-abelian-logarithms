import Q484.HeightFull.ChosenActualPolySize
import Q484.HeightFull.ChosenActualSingleCard
import Q484.HeightFull.ChosenJointRightScale
import Q484.HeightFull.ChosenJointMassRates
import Q484.MixedFull.CharacterFrequency
namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Q484.Height Q484.Division Real Filter
open Q484.Mixed
open scoped Classical
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true

theorem chosenActualCardTransfer {X : Type} {i : Fintype X} {b : ℝ}
    (h : Real.logb 2 (max 1 (@Fintype.card X i : ℝ)) ≤ b)
    {j : Fintype X} : Real.logb 2 (max 1 (@Fintype.card X j : ℝ)) ≤ b := by
  rw [@Fintype.card_congr X X j i (Equiv.refl X)]
  exact h

theorem chosenActualMass {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (f v : ℕ) (C₀ : ℝ)
    {C₁ A : ℝ} (hc : 1 ≤ C₁) (ha : 43 ≤ A) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (α → β)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox full m J₁
    let Y := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let R := smoothR m
    let P := (m:ℝ)*(deg i:ℝ)^(2*exponent d k)
    let T := J₁ + full.card*(m-1)
    ∀ {D : ℕ}, D ≤ ⌈C₁*P⌉₊ + J₀ →
    let s := Fintype.card ↥(allSelections (Fin k) (β × Fin d))
    let t := Fintype.card (P₁ ⊕ (Fin k → β))
    let D₁ := max D (T*f)
    (Fintype.card (JetIndex d J₀ × Multiplicative (Fin d → ZMod N)):ℝ) ≤ (2:ℝ)^(P*R^A) ∧
    ((D:ℝ)+1)^v ≤ (2:ℝ)^(P*R^A) ∧
    Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ P*R^(A+2) ∧
    (D₁:ℝ)+2 ≤ P*R^(A+2) ∧ (T:ℝ) ≤ P*R^(A+2) ∧
    (1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((D₁:ℝ)+1)*f) +
      Real.logb 2 (1+(J₀:ℝ))*Fintype.card (Fin k × β) ≤ R^(6:ℝ)) ∧
    Real.logb 2 ((D₁:ℝ)+1) ≤ R^(6:ℝ) ∧ (v:ℝ) ≤ R^(6:ℝ) := by
  filter_upwards [chosenJointMassRates scale hk hd f hc,
    chosenJointRightScale scale (show 0 < k by omega) hd f C₀ (A+2),
    chosenActualSingleCard scale d k (show 1 ≤ A by linarith),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 1 (v:ℝ))),
    scale.m_top.eventually (eventually_ge_atTop 1),scale.D_top.eventually (eventually_ge_atTop 1)] with i rates side card hr hm hΔ
  intro m B N J₀ J₁ α β P₁ full _ _ G _ S qG hs hq W₀ Y₁ T₁ Y R P T D hD s t D₁
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  have hv : (v:ℝ) ≤ R^(6:ℝ) := ((le_max_right _ _).trans hr).trans
    ((Real.rpow_one R).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)))
  have hmP : (m:ℝ) ≤ P := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hΔ) (by unfold exponent; positivity))
  have hP : 1 ≤ P := (show 1 ≤ (m:ℝ) by exact_mod_cast hm).trans hmP
  have bounds := rates S qG hs hq hD (show 42 ≤ A+2 by linarith)
  have rhs := side (D:=D₁) bounds.2.1
  have hcard := card 0
  have hbase : (m:ℝ)*(deg i:ℝ)^0 ≤ P := by simpa only [pow_zero,mul_one] using hmP
  have hu : (6:ℝ)+6 ≤ A := by linarith only [ha]
  have hc₁ : (m:ℝ)*(deg i:ℝ)^0*R^A ≤ P*R^A :=
    mul_le_mul_of_nonneg_right hbase (by positivity)
  have hc₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc₁
  have hpow := chosenActualPolySize (D:=D) (deg:=D₁) (u:=6) (A:=A)
    (le_max_left D (T*f)) hR hP hu rhs.2 hv
  have h1 : (Fintype.card (JetIndex d J₀ × Multiplicative (Fin d → ZMod N)):ℝ) ≤ (2:ℝ)^(P*R^A) := hcard.trans hc₂
  have h2 : ((D:ℝ)+1)^v ≤ (2:ℝ)^(P*R^A) := hpow
  refine ⟨h1,h2,?_,bounds.2.1,bounds.2.2,rhs.1,rhs.2,hv⟩
  exact bounds.1
#print axioms chosenActualMass
end Q484.CompareFull.Split
