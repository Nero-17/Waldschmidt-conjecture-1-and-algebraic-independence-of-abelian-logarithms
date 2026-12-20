import Q484.SignedDirection.UnifiedGuardSampleFees
namespace Q484.JointCrystal
open Q484.Scales Q484.Stopping Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical
set_option maxHeartbeats 3000000
theorem unifiedGuardPackingFees {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d)
    {α s v u : ℝ} (ha : 0 < α) (hs : 0 ≤ s) (hv : 0 ≤ v)
    (hu : v+s+1 ≤ u) (h44 : 44 ≤ u) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let P := precision α m (deg i)
    let Z := P*R^v
    let cap := P*R^u*Real.log 2
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := jetOrder m + full.card*(m-1)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N), (∀ r, Function.Bijective (q r)) →
    let w := Fintype.card (Fin k × β → G)
    let small := Real.log ((w*T.factorial : ℕ):ℝ) / Real.log 2
    small * Real.log 2 ≤ cap ∧ (T:ℝ)*Real.log ((1:ℕ):ℝ) ≤ cap ∧
    ∀ (a c : ℕ), 0 < a → (a:ℝ) ≤ R^s → (c:ℝ) ≤ R^s →
    ∀ (ball H Hbudget A logn g : ℝ),
    ball ≤ Z*Real.log 2 → H ≤ Z*Real.log 2 → Hbudget ≤ Z → A ≤ Z →
    logn ≤ Z*Real.log 2 → g ≤ Z*Real.log 2 →
    let height := logn + g
    let polyHeight := logn / Real.log 2
    let B := ⌈(ball + a*H)/Real.log 2⌉₊
    let Bp := ⌈(ball + a*height)/Real.log 2⌉₊
    ball + a*H ≤ B*Real.log 2 ∧ ball + a*height ≤ Bp*Real.log 2 ∧
    (B + Hbudget + Real.log ((a.factorial:ℝ)^c)/Real.log 2 + A)*Real.log 2 ≤ cap ∧
    (Bp + (height/Real.log 2 + polyHeight))*Real.log 2 ≤ cap := by
  have h₂ := Real.log_pos (show (1:ℝ)<2 by norm_num)
  filter_upwards [Q484.CompareFull.entry75JinSizes scale hk hd (show 0 < 1 by decide),
    scale.m_top.eventually (eventually_ge_atTop 1), scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 8),
    scale.precision_square 0 (s+s+s+1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (1/Real.log 2))]
    with i sizes hm hd₀ hr sq hr₂
  intro m N β R P Z cap P₁ full T nz nb G _ _ q hq w small
  change 8 ≤ R at hr
  have hr₁ : 1 ≤ R := by linarith
  have hr₀ : 0 < R := by linarith
  have hmp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hd₀) (by positivity : 0 ≤ 2*α))
  have hm₁ : (1:ℝ) ≤ m := by exact_mod_cast hm
  have hp := (Nat.cast_nonneg _).trans hmp
  have hpz : P ≤ Z := le_mul_of_one_le_right hp (Real.one_le_rpow hr₁ hv)
  have hz := (hm₁.trans hmp).trans hpz
  have hcost := (sizes q hq ((m:ℝ)*R^44) le_rfl).2.2.2
  simp only [Nat.cast_one,Real.log_one,mul_zero,add_zero] at hcost
  refine ⟨hcost.trans ?_,?_,?_⟩
  · unfold cap
    exact mul_le_mul_of_nonneg_right (mul_le_mul hmp (by
      simpa using Real.rpow_le_rpow_of_exponent_le hr₁ h44) (by positivity) hp) h₂.le
  · simp only [Nat.cast_one,Real.log_one,mul_zero]
    unfold cap
    positivity
  intro a c ha₁ ha₂ hc ball H Hbudget A logn g hb hh hh₁ hA hn hg
  have hfac : (c:ℝ)*a*a ≤ Z*Real.log 2 := by
    have hm₀ : 0 < (m:ℝ) := by linarith
    change precision 0 m (deg i)*R^(s+s+s+1) ≤ (m:ℝ)^2 at sq
    simp only [precision,mul_zero,Real.rpow_zero,mul_one,pow_two] at sq
    have hs₁ := le_of_mul_le_mul_left sq hm₀
    have hrlog : 1 ≤ R*Real.log 2 := (div_le_iff₀ h₂).mp hr₂
    calc
      _ ≤ R^s*R^s*R^s := by gcongr
      _ ≤ R^s*R^s*R^s*(R*Real.log 2) := le_mul_of_one_le_right (by positivity) hrlog
      _ = R^(s+s+s+1)*Real.log 2 := by
        rw [Real.rpow_add_one hr₀.ne' (s+s+s),Real.rpow_add hr₀ (s+s) s,Real.rpow_add hr₀ s s]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (hs₁.trans (hmp.trans hpz)) h₂.le
  have hcap : 8*Z*R^s*Real.log 2 ≤ cap := by
    calc
      _ ≤ R*Z*R^s*Real.log 2 := by gcongr
      _ = P*R^(v+s+1)*Real.log 2 := by
        unfold Z
        rw [Real.rpow_add_one hr₀.ne' (v+s),Real.rpow_add hr₀ v s]
        ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le hr₁ hu) hp) h₂.le
  obtain ⟨h₁,h₂',h₃,h₄⟩ := unifiedGuardSampleFees (R^s) Z a c (Real.one_le_rpow hr₁ hs)
    hz ha₁ ha₂ hfac ball H Hbudget A logn g hb hh hh₁ hA hn hg
  exact ⟨h₁,h₂',h₃.trans hcap,h₄.trans hcap⟩
#print axioms unifiedGuardPackingFees
end Q484.JointCrystal
