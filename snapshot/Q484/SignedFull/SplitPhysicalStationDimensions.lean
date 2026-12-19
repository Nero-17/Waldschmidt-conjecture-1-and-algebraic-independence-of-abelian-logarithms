import Q484.SignedFull.PhysicalStationDimensions
import Q484.SignedFull.SplitLocalized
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

theorem splitPhysicalStationDimensions {seq : ℕ → ℕ} {deg : ℕ → ℝ}
    (hm : Tendsto seq atTop atTop) (hdeg : Tendsto deg atTop atTop)
    (hr : (fun i => Real.log (smoothR (seq i))) =o[atTop] (fun i => Real.log (deg i)))
    (hlg : (fun i => Real.log (deg i)) =o[atTop] (fun i => Real.log (seq i : ℝ)))
    {k d : ℕ} (hk : 2 ≤ k) (hd : 0 < d) (ha : 0 < exponent d k) :
    ∀ᶠ i in atTop,
    let m := seq i
    let u := auxU k m
    40 ≤ u ∧ ∀ {E : ℝ} {target : Option ℝ} {power : ℕ} {K Cside C : ℝ}
      {S : AddSubgroup ((Fin k → Fin d) → ZMod (m^k))}
      {g : (Matrix (Fin d) (Fin d) (ZMod (m^k)))ˣ}
      {direction : (Fin k → Fin d) → ℂ}
      {Ξ F : Type} [Field F] {τ : F →+* ℂ}
      {I : Type} [Fintype I] [DecidableEq I] {letters : Ξ → Matrix I I F}
      {H b N s : ℕ},
      Q484.CompareFull.Split.LocalizedLetters (deg i) E target power K Cside C S g direction τ I letters H b N s →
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
  intro E target power K Cside C S g direction Ξ F _ τ I _ _ letters H b N s hlocal ca ci hp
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
