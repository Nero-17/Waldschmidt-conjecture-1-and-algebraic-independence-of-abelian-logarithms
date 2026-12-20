import Q484.HeightFull.ChosenSplitScale
import Q484.SignedFull.DirectGridFactorCost
namespace Q484.HeightGrid.Direct
open Q484.Scales Filter
set_option maxHeartbeats 1500000
theorem orbit_raw_cost {seq Δ : ℕ → ℕ} (scale : PaperScale seq Δ)
    {k : ℕ} (hk : 2 ≤ k) (d₀ : ℕ) {β α₁ : ℝ} (hβ : 0 ≤ β) (hgap : β < α₁)
    (cW cM : ℝ) :
    ∀ᶠ i in atTop,
      let m := seq i
      let u := auxU k m
      let rad := smoothR m
      ∀ {n len : ℕ} {W R M : ℝ},
      n ≤ d₀^k*⌈(X m)^3⌉₊^k*gridS k m → len ≤ k*(k*(3*2^k)) →
      0 ≤ W → 1 ≤ R → W*R ≤ (m:ℝ)*rad^cW →
      M ≤ precision β m (Δ i)*rad^cM →
      (((u^100:ℕ):ℝ)+1)*(0+(20*W+M*((len:ℝ)+1))*((n:ℝ)+2)) ≤ 39*precision α₁ m (Δ i) := by
  filter_upwards [eventual_grid_product scale hk d₀ (k*(k*(3*2^k))),
    precision_gap scale hgap k 42 101 (max cW cM),
    scale.D_top.eventually (eventually_ge_atTop 1),
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1),
    ((U_top (by omega : 0 < k)).comp scale.m_top).eventually (eventually_ge_atTop 1)] with i prod gap hΔ hr hu
  intro m u rad n len W R M hn hl hW hR hw hM
  let B := precision β m (Δ i)*rad^(max cW cM)
  have hp : 0 ≤ precision β m (Δ i) := by unfold precision; positivity
  have hrad : 0 < rad := smoothR_pos _
  have hB : 0 ≤ B := by unfold B; positivity
  have hm : (m:ℝ) ≤ precision β m (Δ i) := le_mul_of_one_le_right (Nat.cast_nonneg _)
    (Real.one_le_rpow (Nat.one_le_cast.mpr hΔ) (by positivity))
  have hw' : W ≤ B := (le_mul_of_one_le_right hW hR).trans (hw.trans
    (mul_le_mul hm (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ rad from hr) (le_max_left _ _))
      (by positivity) hp))
  have hM' : M ≤ B := hM.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow_of_exponent_le (show 1 ≤ rad from hr) (le_max_right _ _)) hp)
  have hs : 20*W+M*((len:ℝ)+1) ≤ 21*B*((len:ℝ)+1) := by
    linarith only [hw',mul_le_mul_of_nonneg_right hM' (by positivity : 0 ≤ (len:ℝ)+1),
      mul_nonneg hB (Nat.cast_nonneg len : (0:ℝ) ≤ len)]
  have ht : ((u^100:ℕ):ℝ)+1 ≤ 2*(u:ℝ)^100 := by
    rw [Nat.cast_pow]
    linarith only [one_le_pow₀ (Nat.one_le_cast.mpr (show 1 ≤ u from hu) : (1:ℝ) ≤ u) (n:=100)]
  rw [zero_add]
  rw [show (101:ℝ) = ((101:ℕ):ℝ) by norm_num,Real.rpow_natCast] at gap
  calc
    _ ≤ (((u^100:ℕ):ℝ)+1)*(21*B*((len:ℝ)+1)*((n:ℝ)+2)) := by gcongr
    _ ≤ 2*(u:ℝ)^100*(21*B*(u:ℝ)) := by
      rw [mul_assoc (21*B)]
      exact mul_le_mul ht (mul_le_mul_of_nonneg_left (prod hn hl) (by positivity)) (by positivity) (by positivity)
    _ = precision β m (Δ i)*(42*(u:ℝ)^101*rad^(max cW cM)) := by unfold B; ring
    _ ≤ _ := gap.trans (le_mul_of_one_le_left (by unfold precision; positivity) (by norm_num))

#print axioms orbit_raw_cost
end Q484.HeightGrid.Direct
