import Q484.QuantFull.TowerScaleBound
import Q484.QuantFull.TowerHeightGrowth
import Q484.QuantFull.TowerRegGrowth
import Q484.QuantFull.TowerTorusGrowth
import Q484.QuantFull.TowerFinalGrowth
namespace Q484.QuantTheta
open Q484.Scales Q484.Smooth Filter Q484.Mixed Q484.Main Q484.General Q484.Readout
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000

theorem eventualTowerScaleBound {m aux : ℕ → ℕ} (scale : PaperScale m aux)
    (ρ T : Type) [Fintype ρ] [Fintype T] (dim l b d₀ w count : ℕ)
    {G Htor : ℝ} (hG : 0 ≤ G) (htor : 0 ≤ Htor) :
    ∀ᶠ j in atTop, ∀ u : ℝ, ((towerLargeExponent d₀ w + 130 : ℕ):ℝ) ≤ u →
      towerScaleBound ρ dim l b d₀ w (Fintype.card T) count (m j) G Htor u := by
  let a := d₀+w+55
  let t := a+w+d₀+60
  let z := towerLargeExponent d₀ w
  filter_upwards [towerHeightGrowth ρ scale dim l b d₀ w hG, towerRegGrowth scale ρ l dim b d₀ w a,
    towerTorusGrowth scale l a t w T htor,towerFinalGrowth scale z count,
    (smooth_top.comp scale.m_top).eventually (eventually_ge_atTop 1)]
    with j hh hg ht hf hR
  intro u hu
  unfold towerScaleBound
  intro R J d H₀ U V aMax n B₀ B G₁ x recvHeight a₀ hB₀ hB₀' hB hB' hG₁ hG₁' hx hr ha ha'
    H deg L reg card Hfirst torus height Hbudget B' A'
  obtain ⟨hH,hH',_,hZ⟩ := hh B₀ hB₀ hB₀'
  obtain ⟨hL,hreg⟩ := hg B G₁ _ hB hB' hG₁ hG₁' hZ
  obtain ⟨hpos,hh',hb,hm⟩ := ht H L reg (fun _ : Unit => a₀) hH hH' hL hreg (fun _ => ha')
  refine ⟨hpos,hm (),?_⟩
  have hz : w ≤ z := by unfold z towerLargeExponent; omega
  have hle : (m j:ℝ)*R^w ≤ (m j:ℝ)*R^z :=
    mul_le_mul_of_nonneg_left (pow_le_pow_right₀ (show 1 ≤ R from hR) hz) (Nat.cast_nonneg _)
  have hs := hf x height Hbudget recvHeight aMax
  rw [Real.rpow_natCast] at hs
  exact hs (hx.trans hle) hh' hb (hr.trans hle) le_rfl u (by simpa only [Nat.ceil_natCast] using hu)

#print axioms eventualTowerScaleBound
end Q484.QuantTheta
