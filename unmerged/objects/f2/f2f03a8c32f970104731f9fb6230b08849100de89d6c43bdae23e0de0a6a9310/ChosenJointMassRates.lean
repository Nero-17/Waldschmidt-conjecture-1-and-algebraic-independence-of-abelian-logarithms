import Q484.CompareFull.PrincipalDimension
import Q484.HeightFull.RankStopWavePrecision

namespace Q484.CompareFull.Split
open Q484.TraceNext Q484.Tensor Q484.Smooth Q484.Scales Q484.Stopping Q484.Compression
open Q484.MovingCompare Q484.Upper Q484.Corners Real Filter
open scoped Classical
set_option maxRecDepth 16384
set_option maxHeartbeats 1800000
set_option synthInstance.maxSize 8192

private theorem jointMassScalar {R P C₁ C₂ : ℝ} {m f n : ℕ}
    (hR : 8 ≤ R) (hm : 1 ≤ (m:ℝ)) (hp : (m:ℝ) ≤ P)
    (hf : (f:ℝ) ≤ R) (hn : (n:ℝ) ≤ R) (hc : 1 ≤ C₁) (hc' : C₁ ≤ R)
    (he : 42 ≤ C₂) :
    let T := ⌈(m:ℝ)*R^20⌉₊ + n*(m-1)
    let D := ⌈C₁*P⌉₊ + ⌈(m:ℝ)*R^40⌉₊
    R ≤ P*R^C₂ ∧ ((max D (T*f):ℕ):ℝ)+2 ≤ P*R^C₂ ∧ (T:ℝ) ≤ P*R^C₂ := by
  intro T D
  have h1 : 1 ≤ R := by linarith
  have hp1 := hm.trans hp
  have h0 : 0 ≤ P := by linarith
  have ha : R ≤ P*R^40 := calc
    R = 1*R^1 := by ring
    _ ≤ _ := mul_le_mul hp1 (pow_le_pow_right₀ h1 (by decide : 1 ≤ 40)) (by positivity) h0
  have h20 : (m:ℝ)*R^20 ≤ P*R^40 :=
    mul_le_mul hp (pow_le_pow_right₀ h1 (by decide : 20 ≤ 40)) (by positivity) h0
  have hPR : P*R ≤ P*R^40 := by
    simpa only [pow_one] using mul_le_mul_of_nonneg_left
      (pow_le_pow_right₀ h1 (by decide : 1 ≤ 40)) h0
  have ht : (T:ℝ) ≤ 3*(P*R^40) := by
    have hmn : ((m-1:ℕ):ℝ) ≤ P := (Nat.cast_le.mpr (Nat.sub_le m 1)).trans hp
    have hm' := mul_le_mul hn hmn (Nat.cast_nonneg _) (by linarith : 0 ≤ R)
    unfold T
    rw [Nat.cast_add,Nat.cast_mul]
    linarith only [hm',hPR,h20,ha,h1,Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*R^20)]
  have hd : (D:ℝ) ≤ 3*(P*R^40) := by
    unfold D
    rw [Nat.cast_add]
    linarith only [ha,hR,hPR,mul_le_mul_of_nonneg_right hc' h0,
      mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ R^40),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ C₁*P),
      Nat.ceil_lt_add_one (by positivity : 0 ≤ (m:ℝ)*R^40)]
  have hlim : 8*(P*R^40*R) ≤ P*R^C₂ := calc
    _ ≤ R*(P*R^40*R) := mul_le_mul_of_nonneg_right hR (by positivity)
    _ = P*R^42 := by ring
    _ ≤ _ := by
      rw [← Real.rpow_natCast]
      exact mul_le_mul_of_nonneg_left
        (Real.rpow_le_rpow_of_exponent_le h1 (by exact_mod_cast he)) h0
  have hstep := le_mul_of_one_le_right (by positivity : 0 ≤ P*R^40) h1
  have htf := mul_le_mul ht hf (Nat.cast_nonneg _) (by positivity)
  rw [Nat.cast_max,Nat.cast_mul]
  refine ⟨by linarith only [ha,hstep,hlim,hR], ?_, by linarith only [ht,hstep,hlim,ha,hR]⟩
  rw [← le_sub_iff_add_le]
  exact max_le (by linarith only [hd,hstep,hlim,ha,hR]) (by linarith only [htf,hstep,hlim,ha,hR])
theorem chosenJointMassRates {seq deg : ℕ → ℕ} (scale : PaperScale seq deg)
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (f : ℕ) {C₁ : ℝ} (hc : 1 ≤ C₁) :
    ∀ᶠ i in atTop,
    let m := seq i
    let B := ⌈(X m)^3⌉₊
    let N := m^k
    let J₀ := jetOrder m
    let J := ⌈(m:ℝ) * smoothR m ^ 20⌉₊
    let α := Fin k
    let β := Fin B
    let P₁ := ↥((fullSelectionIndices α (β × Fin d))ᶜ)
    let F₁ := collapsedFull P₁ (α → β)
    let total := d^k*F₁.card
    let slots := k*(B*d)
    ∀ [NeZero N] [Nonempty β] {G : Type} [Fintype G]
      (S : AddSubgroup ((α → Fin d) → ZMod N))
      (qG : α × β → G → Fin d → ZMod N),
    S.index = m → (∀ r, Function.Bijective (qG r)) →
    let W₀ := (α × β → JetIndex d J₀)
    let I₁ := (Fin slots → Fin N)
    let Y₁ := Subtype (allowedLabels β (S : Set ((α → Fin d) → ZMod N)))
    let T₁ := RetainedBox F₁ m J
    let X := Y₁ × ((T₁ × (α × β → G)) × W₀)
    let R := smoothR m
    let P := (m:ℝ)*(deg i:ℝ)^(2*exponent d k)
    let T := J + F₁.card*(m-1)
    ∀ {D : ℕ}, D ≤ ⌈C₁*P⌉₊ + J₀ →
    ∀ {C₂ : ℝ}, 42 ≤ C₂ →
    Real.logb 2 (max 1 (Fintype.card X:ℝ)) ≤ P*R^C₂ ∧
    ((max D (T*f):ℕ):ℝ)+2 ≤ P*R^C₂ ∧ (T:ℝ) ≤ P*R^C₂ := by
  have hx : Tendsto Q484.Scales.X atTop atTop := by
    have hl : Tendsto (fun m : ℕ => log (m:ℝ)) atTop atTop :=
      tendsto_log_atTop.comp tendsto_natCast_atTop_atTop
    refine tendsto_atTop.2 fun a => ?_
    filter_upwards [hl.eventually (eventually_ge_atTop (a * log 2))] with m hm
    exact (le_div_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))).mpr hm
  filter_upwards [principalDimension scale hk hd,
    (hx.comp scale.m_top).eventually (eventually_ge_atTop 2),
    (scale.U_R k 1 (a:=1) zero_lt_one).bound zero_lt_one,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop (max 8 (max C₁ (f:ℝ)))),
    scale.m_top.eventually (eventually_ge_atTop 1),
    scale.D_top.eventually (eventually_ge_atTop 1)] with i dims hx₂ hu hr hm hdg
  intro m B N J₀ J α β P₁ F₁ total slots nz nb G fg S qG hs hq W₀ I₁ Y₁ T₁ X R P T D hD C₂ he
  have hdim : Fintype.card X ≤ 2^(auxU k m/2) := (dims S qG hs hq).2.2.1
  have hr' : max 8 (max C₁ (f:ℝ)) ≤ R := hr
  obtain ⟨h8,hc',hf⟩ := (show 8 ≤ R ∧ C₁ ≤ R ∧ (f:ℝ) ≤ R by simpa only [max_le_iff] using hr')
  have hu' : (auxU k m:ℝ) ≤ R := by
    simpa only [Real.rpow_one, one_mul, Real.norm_of_nonneg (Nat.cast_nonneg _),
      Real.norm_of_nonneg (smoothR_pos (seq i)).le] using hu
  have h2 : 2 ≤ Q484.Scales.X m := hx₂
  have h1 : 1 ≤ Q484.Scales.X m := by linarith
  have h0 : 0 ≤ Q484.Scales.X m := by linarith
  have hb : (B:ℝ) ≤ Q484.Scales.X m^4 := by
    refine (Nat.ceil_lt_add_one (by positivity : 0 ≤ Q484.Scales.X m^3)).le.trans ?_
    rw [pow_succ _ 3]
    exact (add_le_add le_rfl (one_le_pow₀ h1)).trans
      (by rw [← mul_two]; exact mul_le_mul_of_nonneg_left h2 (by positivity))
  have hn : (F₁.card:ℝ) ≤ R := by
    have hcard : F₁.card = B^k := by simp [F₁,collapsedFull,α,β]
    rw [hcard,Nat.cast_pow]
    refine (pow_le_pow_left₀ (Nat.cast_nonneg _) hb k).trans ?_
    rw [← pow_mul]
    exact (pow_le_pow_right₀ h1 (by omega : 4*k ≤ 10*k)).trans ((Nat.le_ceil _).trans hu')
  have hp : (m:ℝ) ≤ P := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (by exact_mod_cast hdg) (by unfold exponent; positivity))
  obtain ⟨hle,hdeg,hT⟩ := jointMassScalar h8 (by exact_mod_cast hm : 1 ≤ (m:ℝ)) hp hf hn hc hc' he
  refine ⟨?_, (add_le_add (Nat.cast_le.mpr (max_le_max hD (le_refl (T*f)))) (le_refl (2:ℝ))).trans hdeg,hT⟩
  apply (Real.logb_le_iff_le_rpow (by norm_num : (1:ℝ)<2) (by positivity)).mpr
  have hcast : (Fintype.card X:ℝ) ≤ (2:ℝ)^(auxU k m/2) := by exact_mod_cast hdim
  refine (max_le (one_le_pow₀ (by norm_num : (1:ℝ) ≤ 2)) hcast).trans ?_
  rw [← Real.rpow_natCast]
  exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
    ((Nat.cast_le.mpr (Nat.div_le_self _ _)).trans (hu'.trans hle))

#print axioms chosenJointMassRates
end Q484.CompareFull.Split

