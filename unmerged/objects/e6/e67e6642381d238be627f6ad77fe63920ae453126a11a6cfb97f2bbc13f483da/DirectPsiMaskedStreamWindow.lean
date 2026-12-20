import Q484.SignedFull.DirectPsiRankStopWindow
import Q484.TraceNext.DimensionPaper
namespace Q484.Signed.Direct
open Q484.Scales Q484.MovingCompare Q484.Upper Q484.TraceNext Filter
set_option maxHeartbeats 1000000

theorem psiMaskedStreamWindow {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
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
    let costU := (m:ℝ)*R^(b+a+200)*R^70
    let polyCost := P*R^(b+14)*R^(b+11)*R^70
    let M := (m:ℝ)*R^(b+a+271)
    2 ≤ R ∧ 1 ≤ m ∧ 0 ≤ P ∧ M ≤ P ∧ P ≤ P₀ ∧
    M = (m:ℝ)*R^(b+a+271) ∧ costU = (m:ℝ)*R^(b+a+270) ∧
    polyCost = P*R^(2*b+95) ∧
    jetOrder m ≤ m*⌈R⌉₊^(k+65) ∧
    (∀ J : ℕ, J ≤ m*⌈R⌉₊^(k+65) → (J:ℝ) ≤ (m:ℝ)*R^(b+7)) ∧
    costU + 2*polyCost ≤ lim ∧
    ∀ costLift : ℝ, costU + (2*polyCost + costLift + Real.log 2) ≤
      lim + costLift + Real.log 2 := by
  intro C
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 2),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop ((2:ℝ)^(k+65))),
    psiRankStopWindow scale ha hα b a (by omega)] with i hm hr he hw
  intro m Δ R P P₀ lim costU polyCost M
  obtain ⟨hp,hmp,hp₀,_,hc⟩ := hw
  have hr2 : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 ≤ R := by linarith
  refine ⟨hr2,hm,hp,hmp,hp₀,rfl,?_,?_,(paper_jet_orders m k hr1).2,?_,hc,?_⟩
  · unfold costU
    rw [mul_assoc, ← pow_add]
  · unfold polyCost
    rw [mul_assoc P, mul_assoc P, ← pow_add, ← pow_add]
    congr 2 <;> omega
  · intro J hj
    have hu : (⌈R⌉₊:ℝ) ≤ 2*R := by linarith [(Nat.ceil_lt_add_one hr0)]
    refine (Nat.cast_le.mpr hj : (J:ℝ) ≤ ((m*⌈R⌉₊^(k+65):ℕ):ℝ)).trans ?_
    rw [Nat.cast_mul, Nat.cast_pow]
    apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
    calc
      _ ≤ (2*R)^(k+65) := pow_le_pow_left₀ (Nat.cast_nonneg _) hu _
      _ ≤ R*R^(k+65) := by rw [mul_pow]; exact mul_le_mul_of_nonneg_right he (by positivity)
      _ = R^(k+65+1) := by rw [pow_succ R (k+65), mul_comm]
      _ ≤ _ := pow_le_pow_right₀ hr1 (by omega)
  · intro costLift
    rw [← add_assoc costU, ← add_assoc costU]
    exact add_le_add (add_le_add hc le_rfl) le_rfl
#print axioms psiMaskedStreamWindow
end Q484.Signed.Direct
