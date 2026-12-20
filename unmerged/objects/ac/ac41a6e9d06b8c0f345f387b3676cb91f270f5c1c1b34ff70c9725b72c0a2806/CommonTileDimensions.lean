import Q484.SignedFull.CommonTileLog
namespace Q484.Signed
open Real
set_option maxHeartbeats 2000000

private theorem tileMaximum {ι : Type*} [Nonempty ι] (f : ι → ℕ) {B : ℝ}
    (hf : ∀ i, (f i : ℝ) ≤ B) : ∃ j, ∀ i, f i ≤ f j := by
  have hfin : (Set.range f).Finite :=
    (Set.finite_Iic ⌊B⌋₊).subset (by
      rintro _ ⟨i,rfl⟩
      exact Nat.le_floor (hf i))
  classical
  have hne : hfin.toFinset.Nonempty := by
    obtain ⟨i⟩ := ‹Nonempty ι›
    exact ⟨f i,hfin.mem_toFinset.mpr ⟨i,rfl⟩⟩
  obtain ⟨x,hx,hmax⟩ := Finset.exists_max_image hfin.toFinset id hne
  obtain ⟨j,rfl⟩ := hfin.mem_toFinset.mp hx
  exact ⟨j,fun i => hmax _ (hfin.mem_toFinset.mpr ⟨i,rfl⟩)⟩

theorem commonTileDimensions {ι : Type*} [Nonempty ι] (a b : ι → ℕ)
    {u H : ℕ} (hu : 40 ≤ u) (hh : 0 < H) {L s : ℝ}
    (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i)
    (hv : ∀ i, logb 2 ((a i:ℝ)*b i*H) ≤ L+1/(u:ℝ)^205)
    (hg : ∀ i, 1000*logb 2 u ≤ s-logb 2 (a i)-2*logb 2 H)
    (hi : ∀ i, u^1000 ≤ b i) :
    ∃ C R : ℕ, 0 < C ∧ 0 < R ∧
      logb 2 ((C:ℝ)*R*H) ≤ L+1/(u:ℝ)^201 ∧
      7+600*logb 2 u ≤ s-logb 2 C-2*logb 2 H ∧
      ∀ i, a i*b i ≤ C*R ∧
        ∃ chunks : ℕ, 0 < chunks ∧ a i*chunks ≤ C ∧ b i ≤ chunks*R := by
  have hu' : 40 ≤ (u:ℝ) := by exact_mod_cast hu
  have hu₀ : 0 < u := by omega
  have hbound (i : ι) : ((a i*b i:ℕ):ℝ) ≤ (2:ℝ)^(L+1/(u:ℝ)^205) := by
    have ha' := ha i
    have hb' := hb i
    push_cast
    exact (le_mul_of_one_le_right (by positivity) (show (1:ℝ) ≤ H by exact_mod_cast hh)).trans
      ((logb_le_iff_le_rpow (by norm_num : (1:ℝ) < 2) (by positivity)).mp (hv i))
  obtain ⟨j,hj⟩ := tileMaximum (fun i => a i*b i) hbound
  obtain ⟨k,hk⟩ := tileMaximum a (fun i =>
    (Nat.cast_le.mpr (Nat.le_mul_of_pos_right (a i) (hb i))).trans (hbound i))
  have hsmall : a k*u^205*u^205 ≤ a j*b j := by
    rw [mul_assoc, ← pow_add]
    exact (Nat.mul_le_mul_left _ ((Nat.pow_le_pow_right hu₀ (show 205+205≤1000 by decide)).trans (hi k))).trans (hj k)
  obtain ⟨C,R,hc,hr,he,hlo,hup,hchunks⟩ :=
    commonTileShape (pow_pos hu₀ 205) (ha k) hsmall
  refine ⟨C,R,hc,hr,?_,?_,fun i => ⟨(hj i).trans hlo,hchunks _ _ (ha i) (hk i) (hj i)⟩⟩
  · have hl := commonTileVolume hc hr (Nat.mul_pos (ha j) (hb j)) (pow_pos hu₀ 205) hh hup
    push_cast at hl
    have he' : 5/(u:ℝ)^205 ≤ 1/(u:ℝ)^201 := by
      rw [show (205:ℕ) = 4+201 by decide,pow_add,div_mul_eq_div_div]
      apply div_le_div_of_nonneg_right _ (by positivity)
      apply (div_le_iff₀ (by positivity)).2
      have h := pow_le_pow_left₀ (by norm_num : (0:ℝ)≤40) hu' 4
      norm_num at h
      linarith
    rw [show 5/(u:ℝ)^205 = 1/(u:ℝ)^205 + 4/(u:ℝ)^205 by ring] at he'
    exact hl.trans ((add_le_add (hv j) le_rfl).trans (by rw [add_assoc]; exact add_le_add le_rfl he'))
  · have hu₁ : 1 ≤ logb 2 (u:ℝ) := by
      have h := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by norm_num : (0:ℝ)<2)
        (show (2:ℝ)≤u by linarith)
      rwa [logb_self_eq_one (by norm_num)] at h
    have he' : ((C:ℕ):ℝ) ≤ (a k:ℝ)*((u:ℝ)^205*2) := by
      rw [he]
      push_cast
      exact mul_le_mul_of_nonneg_left (by
        have h := one_le_pow₀ (show (1:ℝ)≤u by linarith) (n:=205)
        linarith) (by positivity)
    have hlog := logb_le_logb_of_le (by norm_num : (1:ℝ)<2) (by positivity) he'
    have ha' := ha k
    rw [logb_mul (by positivity) (by positivity), logb_mul (by positivity) (by positivity),
      logb_pow,logb_self_eq_one (by norm_num)] at hlog
    push_cast at hlog
    linarith only [hlog,hu₁,hg k]
end Q484.Signed

