import Q484.CompareFull.JetCost
import Q484.CompareFull.JetNorm
namespace Q484.CompareFull
open Q484.Stopping Q484.Scales Q484.Smooth Q484.Compression Q484.Upper Filter
open scoped Classical NumberField
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 900000
theorem jetRightBudget {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d c₀ : ℕ} (hk : 2 ≤ k) (hdim : 0 < d) (hc₀ : 0 < c₀) (C : ℕ) (A : ℝ) :
    ∀ᶠ i in atTop,
    let m := seq i
    let N := m ^ k
    let β := Fin ⌈X m^3⌉₊
    let R := smoothR m
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ)*R^20⌉₊
    let P₁ := ↥((fullSelectionIndices (Fin k) (β × Fin d))ᶜ)
    let full := collapsedFull P₁ (Fin k → β)
    let T := J+full.card*(m-1)
    let small := (m:ℝ)*R^((C+129:ℕ):ℝ)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Group G] [Fintype G]
      (q : Fin k × β → G → Fin d → ZMod N) (_hq : ∀ r, Function.Bijective (q r))
      {b : ℝ}, 0 ≤ b → b ≤ (m:ℝ)^A →
      (1 + Fintype.card (↥(allSelections (Fin k) (β × Fin d))) *
        (Fintype.card (P₁ ⊕ (Fin k → β)) : ℝ) * b *
        (1 + J₀ : ℝ)^Fintype.card (Fin k × β)) ^ T ≤ (2:ℝ)^small ∧
      Real.log ((Fintype.card (Fin k × β → G)*c₀^T*T.factorial : ℕ):ℝ) ≤ small*Real.log 2 := by
  filter_upwards [jetCost scale hk hdim hc₀, jetNorm scale hk hdim A,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)] with i cost norm hr
  intro m N β R J₀ J P₁ full T small nz nb G _ _ q hq b hb hb'
  have hs : (m:ℝ)*R^45 ≤ small := by
    dsimp only [small]
    rw [Real.rpow_natCast]
    exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ R from hr)
      (by omega : 45 ≤ C+129)) (Nat.cast_nonneg _)
  have hlog := (cost (K:=ℚ) q hq).2
  rw [normalizedLogNorm_natCast] at hlog
  exact ⟨(norm hb hb').trans (Real.rpow_le_rpow_of_exponent_le (by norm_num) hs),
    hlog.trans (mul_le_mul_of_nonneg_right hs (Real.log_pos (by norm_num)).le)⟩
#print axioms jetRightBudget
end Q484.CompareFull
