import Q484.SingleCrystal.ChainBothTests
import Q484.JointCrystal.CurveBoxChart
namespace Q484.JointCrystal
open Q484.Scales Q484.Smooth Filter

def curveFamilyCap (M : Type) [Fintype M] (c₀ : ℕ) :=
  max c₀ (max (3 * Fintype.card M) (Fintype.card M + 4))

theorem curveFamilyBudget (M : Type) [Fintype M] (c₀ : ℕ)
    {m degree : ℕ → ℕ} (scale : PaperScale m degree) :
    ∀ᶠ j in atTop, let R := smoothR (m j)
                  let c := curveFamilyCap M c₀
                  c₀ ≤ c ∧ Fintype.card M * 3 ≤ c ∧ Fintype.card (CurveBoxBlock M) * 1 ≤ c ∧
                  (c : ℝ) ≤ R ∧ c ≤ ⌈R^31⌉₊^2 ∧
                  ∀ q : ℕ, q ≤ ⌊R⌋₊^38 → (q * Fintype.card M) * (2+1) ≤ ⌊R⌋₊^40 := by
  let c := curveFamilyCap M c₀
  filter_upwards [(smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (c:ℝ)),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with j hj h₁
  intro R c'
  dsimp only [c']
  change (c:ℝ) ≤ R at hj
  change 1 ≤ R at h₁
  have hm : Fintype.card M * 3 ≤ c := by unfold c curveFamilyCap; omega
  refine ⟨le_max_left _ _,hm,?_,hj,?_,?_⟩
  · simp only [CurveBoxBlock,Fintype.card_sum,Fintype.card_fin,Nat.mul_one]
    unfold curveFamilyCap
    omega
  · have h : c ≤ ⌈R^31⌉₊ := by
      exact_mod_cast hj.trans ((le_self_pow₀ h₁ (by norm_num : (31:ℕ) ≠ 0)).trans (Nat.le_ceil _))
    exact h.trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _)
  · intro q hq
    rw [mul_assoc,show (40:ℕ) = 38 + 2 by decide,pow_add]
    exact Nat.mul_le_mul hq ((hm.trans (Nat.le_floor hj)).trans (Nat.le_self_pow (by decide : (2:ℕ) ≠ 0) _))

#print axioms curveFamilyBudget
end Q484.JointCrystal
