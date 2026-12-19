import Q484.Scales.TensorScale

namespace Q484.CrystalFull
open Q484.Scales Filter

theorem joint_dynamic_key {b k : ℕ} (hk : 0 < k) (m : ℕ) :
    Nonempty (Fin (b * ⌈X m ^ 3⌉₊ ^ k) ↪ (Fin k → Fin (b * ⌈X m ^ 3⌉₊))) := by
  apply Function.Embedding.nonempty_of_card_le
  simp only [Fintype.card_fun,Fintype.card_fin,mul_pow]
  exact Nat.mul_le_mul_right _ (Nat.le_self_pow (by omega) _)

theorem joint_fixed_key_impossible {b k : ℕ} (hb : 0 < b) (hk : 0 < k)
    (κ : Type) [Fintype κ] :
    ∀ᶠ m : ℕ in atTop, IsEmpty (Fin (b * ⌈X m ^ 3⌉₊ ^ k) ↪ (Fin k → κ)) := by
  have h₂ : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have hx : Tendsto X atTop atTop := by
    have h : Tendsto (fun m : ℕ => Real.log (m:ℝ)) atTop atTop :=
      Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [tendsto_atTop.1 h (a * Real.log 2)] with m hm
    exact (le_div_iff₀ h₂).mpr hm
  filter_upwards [hx.eventually (eventually_gt_atTop ((Fintype.card κ ^ k : ℕ):ℝ)),
    hx.eventually (eventually_ge_atTop 1)] with m hm h1
  constructor
  intro key
  have he := Fintype.card_le_of_injective key key.injective
  simp only [Fintype.card_fun,Fintype.card_fin] at he
  have ht : Fintype.card κ ^ k < ⌈X m ^ 3⌉₊ := by
    have hl : X m ≤ X m ^ 3 := by
      simpa using pow_le_pow_right₀ h1 (by decide : 1 ≤ 3)
    exact_mod_cast (hm.trans_le (hl.trans (Nat.le_ceil _)))
  exact ht.not_ge ((Nat.le_self_pow (by omega : k ≠ 0) _).trans
    ((Nat.le_mul_of_pos_left _ hb).trans he))

end Q484.CrystalFull
