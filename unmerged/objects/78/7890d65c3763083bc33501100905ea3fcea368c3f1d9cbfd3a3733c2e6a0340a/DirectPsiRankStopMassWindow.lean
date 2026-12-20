import Q484.SignedFull.DirectPsiMaskedStreamWindow
namespace Q484.Signed.Direct
open Q484.Scales Q484.MovingCompare Q484.CompareFull.Split Q484.Upper Filter
set_option maxHeartbeats 1000000

theorem psiRankStopMassWindow {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (ha : 0 < α₁) (hα : α₁ ≤ exponent d k)
    (b a : ℕ) (hb : k+59 ≤ b) :
    let C := 2*b+a+200
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := precision α₁ m Δ
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    let lim := P₀*R^(((C+130:ℕ):ℝ)-1)
    let cap := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let costU := (m:ℝ)*R^(b+a+200)*R^70
    let polyCost := P*R^(b+14)*R^(b+11)*R^70
    let M := (m:ℝ)*R^(b+a+271)
    2 ≤ R ∧ 1 ≤ m ∧ (m:ℝ) ≤ P ∧ M ≤ P ∧ P ≤ P₀ ∧
    costU ≤ cap*Real.log 2 ∧ costU ≤ cap ∧
    M ≤ (m:ℝ)*R^((b+a+271:ℕ):ℝ) ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ P ≤ lim ∧
    costU + 2*polyCost ≤ lim ∧ polyCost ≤ lim ∧
    ∀ (Ccut : ℝ), 0 ≤ Ccut → ∀ J : ℕ, J ≤ m*⌈R⌉₊^(k+65) →
      (J:ℝ) ≤ (m:ℝ)*R^(b+7) ∧ ⌈Ccut*P⌉₊+J ≤ ⌈Ccut*P₀⌉₊+J := by
  intro C
  filter_upwards [psiMaskedStreamWindow scale ha hα b a hb,
    rankStopActualBudget scale hα b a] with i hw hbudget
  intro m Δ R P P₀ lim cap costU polyCost M
  obtain ⟨hr,hm,hp,hmp,hp₀,_,_,_,_,hj,hcost,_⟩ := hw
  obtain ⟨hu,harch,_,_,hcm,h25,hml,hpl,_⟩ := hbudget
  have hr1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hr
  have hmP : (m:ℝ) ≤ P := (le_mul_of_one_le_right (Nat.cast_nonneg m)
    (one_le_pow₀ hr1 : 1 ≤ R^25)).trans (h25.trans hmp)
  refine ⟨hr,hm,hmP,hmp,hp₀,hu,harch,hcm,h25,hml,hpl,hcost,?_,?_⟩
  · have hp' : 0 ≤ P := hp
    have hu' : 0 ≤ costU := by unfold costU; positivity
    have hv : 0 ≤ polyCost := by unfold polyCost; positivity
    exact le_trans (show polyCost ≤ costU + 2*polyCost by linarith only [hu',hv]) hcost
  · intro Ccut hc J hJ
    exact ⟨hj J hJ,Nat.add_le_add_right (Nat.ceil_mono (mul_le_mul_of_nonneg_left hp₀ hc)) J⟩
#print axioms psiRankStopMassWindow
end Q484.Signed.Direct
