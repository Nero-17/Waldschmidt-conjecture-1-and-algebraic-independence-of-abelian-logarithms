import Q484.SignedFull.DirectPsiRankStopMassWindow
namespace Q484.CompareFull.Split
open Q484.Signed.Direct Q484.TraceNext Q484.Scales Q484.MovingCompare Q484.CompareFull.Split Q484.Upper Filter
set_option maxHeartbeats 1000000

theorem rankStopTowerWindow {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (ha : 0 < α₁) (hα : α₁ ≤ exponent d k)
    (b a : ℕ) (hb : k+59 ≤ b) (s₀ : ℕ) (Ccut : ℝ) (hcut : 1 ≤ Ccut) :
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
    2 ≤ R ∧ (s₀:ℝ) ≤ R^64 ∧ 0 ≤ M ∧
    costU ≤ cap*Real.log 2 ∧ costU ≤ cap ∧
    M ≤ (m:ℝ)*R^((b+a+271:ℕ):ℝ) ∧
    (m:ℝ)*R^25 ≤ M ∧ M ≤ lim ∧ P ≤ lim ∧
    costU + 2*polyCost ≤ lim ∧
    ⌈Ccut*P⌉₊ + jetOrder m ≤ ⌈Ccut*P₀⌉₊ + jetOrder m ∧
    polyCost ≤ lim := by
  intro C
  filter_upwards [psiRankStopMassWindow scale ha hα b a hb,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (s₀:ℝ))] with i hw hs
  intro m Δ R P P₀ lim cap costU polyCost M
  obtain ⟨hr,_,_,_,_,hu,harch,hcm,h25,hml,hpl,hcost,hpoly,hdeg⟩ := hw
  have h1 : 1 ≤ R := le_trans (by norm_num : (1:ℝ) ≤ 2) hr
  have hc : (s₀:ℝ) ≤ R^64 := calc
    (s₀:ℝ) ≤ R := hs
    _ = R^1 := (pow_one R).symm
    _ ≤ R^64 := pow_le_pow_right₀ h1 (by decide)
  have hm : 0 ≤ M := by unfold M; positivity
  exact ⟨hr,hc,hm,hu,harch,hcm,h25,hml,hpl,hcost,
    (hdeg Ccut (zero_le_one.trans hcut) (jetOrder m) (paper_jet_orders m k h1).2).2,hpoly⟩
#print axioms rankStopTowerWindow
end Q484.CompareFull.Split
