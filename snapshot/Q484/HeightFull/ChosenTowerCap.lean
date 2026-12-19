import Q484.HeightFull.RankStopTowerWindow
namespace Q484.CompareFull.Split
open Q484.Scales Q484.MovingCompare Q484.Upper Filter

theorem chosenTowerCap {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {d k : ℕ} {α₁ : ℝ} (ha : 0 < α₁) (hα : α₁ ≤ exponent d k)
    (b a : ℕ) (hb : k+59 ≤ b) :
    let C := 2*b+a+200
    ∀ᶠ i in atTop,
    let m := seq i
    let Δ := deg i
    let R := smoothR m
    let P := precision α₁ m Δ
    let P₀ := (m:ℝ)*(Δ:ℝ)^(2*exponent d k)
    ∀ {costU arch polyCost polyArch A : ℝ},
    ((C+130:ℕ):ℝ) ≤ A →
    costU ≤ (m:ℝ)*R^(b+a+200)*R^70 →
    arch ≤ (m:ℝ)*R^(b+a+200)*R^70 →
    polyCost ≤ P*R^(b+14)*R^(b+11)*R^70 →
    polyArch ≤ P*R^(b+14)*R^(b+11)*R^70 →
    let cap := (m:ℝ)*R^((C+129:ℕ):ℝ)
    let lim := P₀*R^(A-1)
    costU ≤ cap*Real.log 2 ∧ arch ≤ cap ∧ costU + 2*polyCost ≤ lim ∧ polyArch ≤ lim := by
  intro C
  filter_upwards [Q484.Signed.Direct.psiRankStopMassWindow scale ha hα b a hb] with i h
  intro m Δ R P P₀ costU arch polyCost polyArch A hA hU harch hc hp cap lim
  obtain ⟨hr,_,_,_,_,hu,ha₀,_,_,_,_,hcost,hpoly,_⟩ := h
  have hlim : P₀*R^(((C+130:ℕ):ℝ)-1) ≤ lim :=
    mul_le_mul_of_nonneg_left (Real.rpow_le_rpow_of_exponent_le
      (le_trans (by norm_num : (1:ℝ) ≤ 2) hr) (sub_le_sub_right hA 1)) (by unfold P₀; positivity)
  exact ⟨hU.trans hu,harch.trans ha₀,(add_le_add hU (mul_le_mul_of_nonneg_left hc
    (by norm_num : (0:ℝ) ≤ 2))).trans (hcost.trans hlim),hp.trans (hpoly.trans hlim)⟩
#print axioms chosenTowerCap
end Q484.CompareFull.Split
