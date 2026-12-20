import Q484.SignedFull.UniformFourPadding
import Q484.TraceNext.DimensionShape
import Q484.Scales.Dyadic

namespace Q484.TraceNext
open Q484.Upper Q484.Corners Q484.Criterion Q484.Compression Q484.Smooth Q484.Readout
open Q484.Tensor Q484.Scales Q484.General Q484.TraceFull Q484.ExtensionsFull Filter Asymptotics
open Q484.MovingCompare Q484.CompareFull Q484.Quant Q484.Spectral Real
open scoped Classical
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 10000000
set_option maxRecDepth 16384

theorem physicalTileShape.grid {m d k ca ci H : ℕ} {degree : ℝ}
    (p : physicalTileShape m degree d k ca ci)
    (hm : 0 < m) (hd : 1 ≤ (⌊degree⌋₊:ℝ)) (ha : 0 < exponent d k)
    (hH : 0 < H) :
    let f := ⌈(X m)^3⌉₊^k
    let N := m^k
    1 ≤ (f:ℝ) → d^k*f ≤ auxU k m →
    log (H:ℝ) ≤ (f:ℝ)*(passiveBeta k d*log (smoothR m)) →
    N^(d^k*f) ≤ ca*ci ∧ GridShape (d^k) m ⌊degree⌋₊ k H (d^k*f) N (gridS k m)
      ca ci H (1/2) (passiveBeta k d) := by
  intro f N hf hu hl
  obtain ⟨w,c,b,v,hw,hwb,hb,_,he,hv,hbudget,hca,hci⟩ := p
  let t := 2*exponent d k*k
  let q := sideMultiplier (fun j => ‖v j‖) (⌊degree⌋₊:ℝ) t (1/2)
  let Q := ∏ j, q j
  have ht : 0 ≤ t := by unfold t; positivity
  have hq : 0 < Q := Finset.prod_pos fun j _ =>
    (coordinate_side_budget v hw hv hd ht (by norm_num : (0:ℝ) ≤ 1/2) hb hbudget).1 j
  have hcover := tileRows_cover b Q hq
  have hi : 0 < tileRows b Q := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul] at hcover
    omega
  have hn : 0 < N := pow_pos hm k
  change c*N^w*b = N^(d^k) at he
  change ca = (c*N^w*Q)^f at hca
  change ci = (tileRows b Q)^f at hci
  have hc : 0 < c := Nat.pos_of_ne_zero fun h => by
    rw [h,zero_mul,zero_mul] at he
    exact (pow_ne_zero _ hn.ne') he.symm
  rw [hca,hci]
  constructor
  · rw [pow_mul,← mul_pow,← he,mul_assoc (c*N^w) Q,mul_comm Q]
    exact Nat.pow_le_pow_left (Nat.mul_le_mul_left _ hcover) _
  refine ⟨hH,by positivity,by positivity,rfl,rfl,rfl,f,w,v,t,(b:ℝ),hw,hwb,hv,ht,
    Nat.cast_pos.mpr hb,hbudget,rfl,hf,hu,hl,?_⟩
  change (((tileRows b Q)^f:ℕ):ℝ) = (⌈(b:ℝ)/Q⌉₊:ℝ)^f ∧
    (((c*N^w*Q)^f:ℕ):ℝ) = ((N:ℝ)^(d^k)*Q/b)^f
  rw [tile_rows_ceil _ _ hq,Nat.cast_pow]
  refine ⟨rfl,?_⟩
  rw [Nat.cast_pow]
  apply congrArg (fun z : ℝ => z^f)
  apply (eq_div_iff (by positivity : (b:ℝ) ≠ 0)).mpr
  have hc' : c*N^w*Q*b = N^(d^k)*Q := by rw [← he]; ring
  exact_mod_cast hc'

theorem physicalRepLower {u b s H N ca ci : ℕ} (hu : 40 ≤ u) (hH : 0 < H)
    (hca : 0 < ca) (hci : 0 < ci) (hN : (2:ℝ)^s ≤ (N:ℝ)) (hc : N^b ≤ ca*ci)
    (gap : 1000*logb 2 u ≤ ((b*s:ℕ):ℝ) - logb 2 ca - 2*logb 2 H) :
    u^1000 ≤ ci := by
  have hx : (2:ℝ)^(b*s) ≤ (ca:ℝ)*ci := by
    rw [mul_comm b s,pow_mul]
    exact (pow_le_pow_left₀ (by positivity) hN b).trans (by exact_mod_cast hc)
  have hl := logb_le_logb_of_le (by norm_num : (1:ℝ) < 2) (by positivity) hx
  rw [logb_pow,logb_self_eq_one (by norm_num),logb_mul (by positivity) (by positivity)] at hl
  have hpos : 0 < u := by omega
  have hh : 0 ≤ logb 2 H := div_nonneg (log_nonneg (by exact_mod_cast hH : 1 ≤ (H:ℝ)))
    (log_nonneg (by norm_num))
  have hi : logb 2 ((u:ℝ)^1000) ≤ logb 2 ci := by
    rw [logb_pow]
    norm_num
    linarith only [hl,hh,gap]
  have hr := Real.rpow_le_rpow_of_exponent_le (by norm_num : (1:ℝ) ≤ 2) hi
  rw [Real.rpow_logb (by norm_num) (by norm_num) (by positivity),
    Real.rpow_logb (by norm_num) (by norm_num) (by positivity)] at hr
  exact_mod_cast hr

end Q484.TraceNext
