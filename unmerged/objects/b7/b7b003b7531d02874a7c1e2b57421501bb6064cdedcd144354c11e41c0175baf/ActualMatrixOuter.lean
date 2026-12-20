import Q484.TraceNext.DimensionOuter

namespace Q484.MovingCompare
open Q484.TraceNext Q484.Tensor Q484.Smooth Q484.Scales Q484.Compression
open Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 5000000
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxSize 8192

private theorem passiveCardBound {A W I : Type} [Fintype A] [Fintype W] [Fintype I]
    (h : 0 < Fintype.card (A × (W × I))) :
    Fintype.card W ≤ Fintype.card (A × (W × I)) := by
  rw [Fintype.card_prod, Fintype.card_prod] at h ⊢
  have ha := Nat.pos_of_mul_pos_right h
  have hw := Nat.pos_of_mul_pos_left h
  exact (Nat.le_mul_of_pos_right _ (Nat.pos_of_mul_pos_left hw)).trans
    (Nat.le_mul_of_pos_left _ ha)

theorem actualMatrixOuter {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (z : ℝ) (hz : 21 ≤ z) :
    ∀ᶠ i in atTop,
    let m := seq i
    let R := smoothR m
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J := ⌈(m:ℝ)*R^20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty β],
    let W := (P₁ → ZMod N) × (α × β → JetIndex d (jetOrder m))
    let H := Fintype.card (JetIndex (F₁ᶜ).card J × (W × (Fin slots → Fin N)))
    0 < H → d^k*F₁.card ≤ auxU k m →
    log (H:ℝ) ≤ (F₁.card:ℝ) * (passiveBeta k d * log R) →
    (Fintype.card ↥(allSelections α (β × Fin d)) : ℝ) ≤ (2:ℝ)^(R^z) →
    (Fintype.card W : ℝ) ≤ (2:ℝ)^((m:ℝ)*R^z) ∧
    (F₁.card:ℝ) ≤ (m:ℝ)*R^z ∧ ((F₁ᶜ).card:ℝ) ≤ (2:ℝ)^(R^z) ∧
    (slots:ℝ) ≤ R^z ∧ (J:ℝ) ≤ (m:ℝ)*R^z := by
  have top := smooth_top.comp scale.m_top
  have h₂ : 0 < log 2 := Real.log_pos (by norm_num)
  filter_upwards [scale.m_top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop 2),
    top.eventually (eventually_ge_atTop (passiveBeta k d / log 2)),
    top.eventually (eventually_ge_atTop ((k:ℝ)*d)),
    (scale.U_R k 1 (by norm_num : (0:ℝ) < 1)).def (by norm_num : (0:ℝ) < 1)] with i hm hr hp hkd hu
  intro m R B N J α β P₁ F₁ slots nz nb W H hH ht hl hκ
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  have hr' : 2 ≤ R := hr
  have hr1 : 1 ≤ R := by linarith
  have hr0 : 0 < R := smoothR_pos m
  simp only [Real.rpow_one, one_mul, Real.norm_eq_abs, abs_of_nonneg
    (Nat.cast_nonneg (α := ℝ) (auxU k (seq i))), abs_of_pos (smoothR_pos _)] at hu
  have hf : (F₁.card:ℝ) ≤ R :=
    (Nat.cast_le.mpr ((Nat.le_mul_of_pos_left _ (pow_pos hd k)).trans ht)).trans hu
  have hB : (B:ℝ) ≤ R := by
    have hb : 0 < B := by simpa only [Fintype.card_fin] using (Fintype.card_pos (α := Fin B))
    have he : F₁.card = B^k := by
      simp only [F₁, collapsedFull, Finset.card_map, Finset.card_univ, Fintype.card_fun,
        α, β, Fintype.card_fin]
    exact (Nat.cast_le.mpr (show B ≤ F₁.card by rw [he]; exact le_self_pow₀ hb (by omega))).trans hf
  have hpow (n : ℕ) (hn : n ≤ 21) : R^n ≤ R^z := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le hr1 ((by exact_mod_cast hn : (n:ℝ) ≤ 21).trans hz)
  have hmz : R^z ≤ (m:ℝ)*R^z := le_mul_of_one_le_left (by positivity) hm'
  refine ⟨?_, hf.trans ((by simpa using hpow 1 (by decide) : R ≤ R^z).trans hmz), ?_, ?_, ?_⟩
  · refine (Nat.cast_le.mpr (passiveCardBound hH)).trans ?_
    change (H:ℝ) ≤ (2:ℝ)^((m:ℝ)*R^z)
    apply (Real.log_le_log_iff (Nat.cast_pos.mpr hH) (by positivity)).mp
    rw [Real.log_rpow (by norm_num : (0:ℝ) < 2)]
    have hp' : passiveBeta k d ≤ R*log 2 := (div_le_iff₀ h₂).mp hp
    have hpos : 0 ≤ passiveBeta k d := by unfold passiveBeta; positivity
    calc
      _ ≤ _ := hl
      _ ≤ R * (R*log 2 * R) := by
        have hlog : log R ≤ R := by linarith [Real.log_le_sub_one_of_pos hr0]
        have hlog' := Real.log_nonneg hr1
        gcongr
      _ = R^3 * log 2 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right ((hpow 3 (by decide)).trans hmz) h₂.le
  · have he : (F₁ᶜ).card = Fintype.card P₁ := by
      simp only [F₁, Finset.card_compl, Fintype.card_sum, collapsedFull,
        Finset.card_map, Finset.card_univ, Nat.add_sub_cancel]
    rw [he]
    exact (Nat.cast_le.mpr (Fintype.card_le_of_injective (fun p : P₁ => p.val)
      Subtype.val_injective)).trans hκ
  · have hkd' : (k:ℝ)*d ≤ R := hkd
    unfold slots
    rw [Nat.cast_mul, Nat.cast_mul, mul_comm (B:ℝ), ← mul_assoc]
    exact (mul_le_mul hkd' hB (Nat.cast_nonneg _) hr0.le).trans (by simpa [sq] using hpow 2 (by decide))
  · have h₁ : 1 ≤ (m:ℝ)*R^20 := one_le_mul_of_one_le_of_one_le hm' (one_le_pow₀ hr1)
    calc
      _ ≤ (m:ℝ)*R^20 + 1 := (Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*R^20)).le
      _ ≤ (m:ℝ)*R^20 * 2 := by linarith
      _ ≤ (m:ℝ)*R^20 * R := mul_le_mul_of_nonneg_left hr' (by positivity)
      _ = (m:ℝ)*R^21 := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left (hpow 21 le_rfl) (Nat.cast_nonneg _)

end Q484.MovingCompare


