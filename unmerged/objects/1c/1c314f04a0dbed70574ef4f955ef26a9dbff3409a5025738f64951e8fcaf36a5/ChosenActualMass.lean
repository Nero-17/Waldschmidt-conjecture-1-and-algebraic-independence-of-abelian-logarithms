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
set_option maxHeartbeats 3000000
set_option backward.isDefEq.respectTransparency true

theorem chosenActualCardTransfer {X : Type} {i : Fintype X} {b : ℝ}
    (h : Real.logb 2 (max 1 (@Fintype.card X i : ℝ)) ≤ b)
    {j : Fintype X} : Real.logb 2 (max 1 (@Fintype.card X j : ℝ)) ≤ b := by
  run_tac do dbg_trace "LP_TACTIC 17"
  rw [@Fintype.card_congr X X j i (Equiv.refl X)]
  run_tac do dbg_trace "LP_TACTIC 18"
  exact h

theorem chosenActualMass {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (f v : ℕ) (C₀ : ℝ)
    {C₁ A : ℝ} (hc : 1 ≤ C₁) (ha : 43 ≤ A) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m^k
    let β := Fin ⌈X m ^ 3⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let J₀ := jetOrder m
    let J₁ := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let R := smoothR m
    let P := (m:ℝ)*(deg i:ℝ)^(2*exponent d k)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G] (S : AddSubgroup ((Fin k → Fin d) → ZMod N)),
    ∀ (qG : Fin k × β → G → Fin d → ZMod N), S.index = m → (∀ r, Function.Bijective (qG r)) → ∀ {D : ℕ}, D ≤ ⌈C₁*P⌉₊ + J₀ →
    let Y := Subtype (allowedLabels β (S : Set ((Fin k → Fin d) → ZMod N))) ×
      ((RetainedBox full m J₁ × (Fin k × β → G)) × (Fin k × β → JetIndex d J₀))
    let s := Fintype.card ↥(allSelections (Fin k) (β × Fin d))
    let t := Fintype.card (P₁ ⊕ (Fin k → β))
    let T := J₁ + full.card*(m-1)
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
  run_tac do dbg_trace "LP_TACTIC 54"
  intro m N β P₁ full J₀ J₁ R P _ _ G _ S qG hs hq D hD Y s t T D₁
  run_tac do dbg_trace "LP_TACTIC 55"
  have hR : 1 ≤ R := (le_max_left _ _).trans hr
  run_tac do dbg_trace "LP_TACTIC 56"
  have hv : (v:ℝ) ≤ R^(6:ℝ) := ((le_max_right _ _).trans hr).trans
    ((Real.rpow_one R).symm.le.trans (Real.rpow_le_rpow_of_exponent_le hR (by norm_num)))
  run_tac do dbg_trace "LP_TACTIC 58"
  have hmP : (m:ℝ) ≤ P := le_mul_of_one_le_right (by positivity)
    (Real.one_le_rpow (by exact_mod_cast hΔ) (by unfold exponent; positivity))
  run_tac do dbg_trace "LP_TACTIC 60"
  have hP : 1 ≤ P := (show 1 ≤ (m:ℝ) by exact_mod_cast hm).trans hmP
  run_tac do dbg_trace "LP_TACTIC 61"
  have bounds := rates S qG hs hq hD (show 42 ≤ A+2 by linarith)
  run_tac do dbg_trace "LP_TACTIC 62"
  have rhs := side (D:=D₁) bounds.2.1
  run_tac do dbg_trace "LP_TACTIC 63"
  have hcard := card 0
  run_tac do dbg_trace "LP_TACTIC 64"
  have hbase : (m:ℝ)*(deg i:ℝ)^0 ≤ P := by simpa only [pow_zero,mul_one] using hmP
  run_tac do dbg_trace "LP_TACTIC 65"
  have hu : (6:ℝ)+6 ≤ A := by linarith only [ha]
  run_tac do dbg_trace "LP_TACTIC 66"
  have hc₁ : (m:ℝ)*(deg i:ℝ)^0*R^A ≤ P*R^A :=
    mul_le_mul_of_nonneg_right hbase (by positivity)
  run_tac do dbg_trace "LP_TACTIC 68"
  have hc₂ := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hc₁
  run_tac do dbg_trace "LP_TACTIC 69"
  have hpow := chosenActualPolySize (D:=D) (deg:=D₁) (u:=6) (A:=A)
    (le_max_left D (T*f)) hR hP hu rhs.2 hv
  run_tac do dbg_trace "LP_TACTIC 71"
  have h1 : (Fintype.card (JetIndex d J₀ × Multiplicative (Fin d → ZMod N)):ℝ) ≤ (2:ℝ)^(P*R^A) := hcard.trans hc₂
  run_tac do dbg_trace "LP_TACTIC 72"
  have h2 : ((D:ℝ)+1)^v ≤ (2:ℝ)^(P*R^A) := hpow
  run_tac do dbg_trace "LP_TACTIC 73"
  have h3 : Real.logb 2 (max 1 (Fintype.card Y:ℝ)) ≤ P*R^(A+2) :=
    chosenActualCardTransfer bounds.1
  run_tac do dbg_trace "LP_TACTIC 75"
  have h4 : (D₁:ℝ)+2 ≤ P*R^(A+2) := bounds.2.1
  run_tac do dbg_trace "LP_TACTIC 76"
  have h5 : (T:ℝ) ≤ P*R^(A+2) := bounds.2.2
  run_tac do dbg_trace "LP_TACTIC 77"
  have h6 : (1 + Real.logb 2 (max 1 (s:ℝ)) + Real.logb 2 (max 1 (t:ℝ)) +
      (Real.logb 2 (max 1 C₀) + Real.logb 2 ((D₁:ℝ)+1)*f) +
      Real.logb 2 (1+(J₀:ℝ))*Fintype.card (Fin k × β) ≤ R^(6:ℝ)) := rhs.1
  run_tac do dbg_trace "LP_TACTIC 80"
  have h7 : Real.logb 2 ((D₁:ℝ)+1) ≤ R^(6:ℝ) := rhs.2
  run_tac do dbg_trace "LP_TACTIC 81"
  exact ⟨h1,h2,h3,h4,h5,h6,h7,hv⟩
#print axioms chosenActualMass
end Q484.CompareFull.Split
