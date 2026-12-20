import Q484.Scales.Paper

namespace Q484.SingleCrystal
open Q484.Scales Filter

theorem pairGuardLogN6 {seq deg : ℕ → ℕ} (paper : PaperScale seq deg)
    (k : ℕ) {a : ℝ} (ha : 0 ≤ a) :
    ∀ᶠ i in atTop,
    let m := seq i
    ∀ arch cost : ℝ, arch ≤ (m:ℝ)*smoothR m^a → cost ≤ (m:ℝ)*smoothR m^a →
    ∃ logCost : ℝ,
      ((k*(3*2^k):ℕ):ℝ)*((k:ℝ)*cost) ≤ logCost*Real.log 2 ∧
      ((k*(3*2^k):ℕ):ℝ)*((auxU k m:ℝ)+(k:ℝ)*((auxU k m:ℝ)+arch+1)+1) ≤ logCost ∧
      logCost ≤ (m:ℝ)*smoothR m^(a+1) := by
  let p : ℝ := ((k*(3*2^k):ℕ):ℝ)
  let C := p * (2 + 3 * (k:ℝ)) + 1
  have hp : 0 ≤ p := by unfold p; positivity
  have hc : 0 < C := by unfold C; positivity
  have hl : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have top := smooth_top.comp paper.m_top
  filter_upwards [paper.m_top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop 1),
    top.eventually (eventually_ge_atTop (p*k / Real.log 2)),
    paper.m_top.eventually (U_pos k),
    (paper.U_R k 1 zero_lt_one).def (show 0 < C⁻¹ by positivity)] with i hm hr hlog hu h
  intro m arch cost harch hcost
  change 1 ≤ smoothR m at hr
  change p * k / Real.log 2 ≤ smoothR m at hlog
  have hU : (1:ℝ) ≤ auxU k m := by exact_mod_cast (show 1 ≤ auxU k m from hu)
  have hm' : (1:ℝ) ≤ m := by exact_mod_cast (show 1 ≤ m from hm)
  let W := (m:ℝ)*smoothR m^a
  have hw : 1 ≤ W := one_le_mul_of_one_le_of_one_le hm' (Real.one_le_rpow hr ha)
  have hw0 : 0 ≤ W := zero_le_one.trans hw
  have hR := smoothR_pos m
  have hcu : C * (auxU k m:ℝ) ≤ smoothR m := by
    apply (le_inv_mul_iff₀ hc).mp
    simpa only [m,Real.rpow_one,Real.norm_eq_abs,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) _),
      abs_of_pos (smoothR_pos (seq i))] using h
  refine ⟨W * smoothR m, ?_, ?_, ?_⟩
  · calc
      _ ≤ p * ((k:ℝ)*W) := by exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcost (Nat.cast_nonneg k)) hp
      _ = W * (p*k) := by ring
      _ ≤ W * (smoothR m * Real.log 2) := mul_le_mul_of_nonneg_left ((div_le_iff₀ hl).mp hlog) hw0
      _ = _ := by ring
  · let V := W * (auxU k m:ℝ)
    have h1 : W ≤ V := le_mul_of_one_le_right hw0 hU
    have h2 : (auxU k m:ℝ) ≤ V := le_mul_of_one_le_left (Nat.cast_nonneg _) hw
    have h3 : 1 ≤ V := hw.trans h1
    calc
      _ ≤ p * (V + (k:ℝ)*(V+V+V)+V) := by
        change arch ≤ W at harch
        have hv := harch.trans h1
        change p * _ ≤ _
        gcongr
      _ ≤ C * V := by unfold C; linarith
      _ = W * (C * (auxU k m:ℝ)) := by unfold V; ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hcu hw0
  · unfold W
    rw [Real.rpow_add hR, Real.rpow_one, mul_assoc]

#print axioms pairGuardLogN6
end Q484.SingleCrystal

