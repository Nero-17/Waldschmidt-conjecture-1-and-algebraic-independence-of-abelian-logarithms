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

theorem physicalStationDimensions {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      LocalizedLetters (deg i) E target power K C S g direction τ I letters H b N s →
      ∀ {ca ci : ℕ}, physicalTileShape m (deg i) d k ca ci →
      0 < H ∧ 0 < ca ∧ 0 < ci ∧ Fintype.card I = H*N^b ∧ N^b ≤ ca*ci ∧
      logb 2 ((ca:ℝ)*ci*H) ≤ ((b*s:ℕ):ℝ) + logb 2 (Fintype.card (sliceData H b N s)) + 1/(u:ℝ)^205 ∧
      1000*logb 2 u ≤ ((b*s:ℕ):ℝ)-logb 2 ca-2*logb 2 H ∧ u^1000 ≤ ci := by
  have scal := floor_scale hm hdeg hr hlg
  have hk' : 0 < k := by omega
  obtain ⟨δ,G,hδ,hG,shape⟩ := shapeBudget scal hk' (by norm_num : (0:ℝ) < 1/2)
    (d^k) (passiveBeta k d)
  have hδ' : δ =o[atTop] (fun i => 1/(auxU k (seq i):ℝ)^205) := by
    simpa only [Real.rpow_neg (Nat.cast_nonneg _),Real.rpow_natCast,one_div] using
      hδ ((205:ℕ):ℝ) (by positivity)
  filter_upwards [shape,outer_dimensions scal hk hd,
    hm.eventually (eventually_gt_atTop 0),scal.D_top.eventually (eventually_ge_atTop 1),
    ((U_top hk').comp hm).eventually (eventually_ge_atTop 40),
    hG.eventually (eventually_ge_atTop 1000), hδ'.bound one_pos,scal.grid_dyadic hk',
    (smooth_top.comp hm).eventually (eventually_ge_atTop 1)] with i budget dims hmi hdi hui hGi hδi dyad hR
  intro m u
  have hu : 40 ≤ u := hui
  refine ⟨hu,?_⟩
  intro E target power K C S g direction Ξ F _ τ I _ _ letters H b N s hlocal ca ci hp
  let f := ⌈(X m)^3⌉₊^k
  have card : Fintype.card I = H*N^b ∧ b = d^k*f ∧ N = m^k ∧ s = gridS k m ∧
      0 < H ∧ 1 ≤ (f:ℝ) ∧ d^k*f ≤ u ∧ log (H:ℝ) ≤ (f:ℝ)*(passiveBeta k d*log (smoothR m)) := by
    refine hlocal (fun Y _ _ _ h b l t => Fintype.card Y = h*l^b ∧ b = d^k*f ∧
      l = m^k ∧ t = gridS k m ∧ 0 < h ∧ 1 ≤ (f:ℝ) ∧ d^k*f ≤ u ∧
      log (h:ℝ) ≤ (f:ℝ)*(passiveBeta k d*log (smoothR m))) ?_
    intro _ α _ _ _ _ _ _ β _ B _ _ _ hN hβ ss _ _ P₁ F₁ _ _ _ _ κ letters' Z hi
      shift reg M₀ D' hDM h hem hdir hM hD e L hL qG hqG
    intros
    obtain ⟨hh,_,hn,haux,hl,hcard⟩ := dims S qG hi hqG
    have hf : F₁.card = f := by
      simp only [F₁,collapsedFull,Finset.card_map,Finset.card_univ,Fintype.card_fun,β,α,Fintype.card_fin]
      rfl
    rw [← hf]
    exact ⟨hcard,rfl,rfl,rfl,hh,hn,haux,hl⟩
  obtain ⟨hcard,rfl,rfl,rfl,hH,hn,haux,hl⟩ := card
  obtain ⟨hcover,sh⟩ := hp.grid hmi (by exact_mod_cast hdi) ha hH hn haux hl
  obtain ⟨hca,hci,_,vol,gap⟩ := budget _ _ _ _ _ _ _ sh
  have hu' : 1 < (u:ℝ) := by exact_mod_cast (show 1 < u by omega)
  have hlog : 0 < logb 2 u := div_pos (log_pos hu') (log_pos (by norm_num))
  have hgap := (le_div_iff₀ hlog).mp (hGi.trans gap)
  have he : δ i ≤ 1/(u:ℝ)^205 := by
    refine (le_abs_self _).trans ?_
    simpa only [Real.norm_eq_abs,one_mul,abs_of_nonneg (show 0 ≤ 1/(auxU k (seq i):ℝ)^205 by positivity)] using hδi
  have hpow : (2:ℝ)^(gridS k m) ≤ ((m^k:ℕ):ℝ) := by
    rw [Nat.cast_pow]
    exact (le_mul_of_one_le_right (by positivity) (one_le_pow₀ hR)).trans dyad.2
  exact ⟨hH,hca,hci,hcard,hcover,vol.trans (add_le_add le_rfl he),hgap,
    physicalRepLower hu hH hca hci hpow hcover hgap⟩

end Q484.TraceNext
