import Q484.Unnumbered20.NormalFourLeg
import Q484.Spectral.StationGeometry
import Q484.Spectral.StepLength
import Q484.Spectral.NetworkSaving

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 2200000 in
theorem normal_station_step {s r : ℕ} {U a : ℝ}
    {C H : Type} [Fintype C] [Fintype H]
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    (ext : ∀ T ∈ targets, T.kirszbraun) (terminal : fixedTerminalFlux targets)
    {f : ProbeImage} (hf : targetImages targets f)
    {G : OrdinarySystem (ExtendedSites s)}
    (normal : ProbeNormal f.cost (extendedPosition s U) G a) (ha : 0 < a)
    (c h : ℝ) (hc₀ : 0 ≤ c) (hh₀ : 0 ≤ h) (hcU : c ≤ U)
    (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (hr : (r : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (j : Fin s) (L : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : A.rank ≤ r) (hB : B.rank ≤ r) :
    G.placed (stepSite j) (correctionTarget C H) (actualStep L A B) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h j.rev.val * log 2 / a) := by
  have h8 : 8 ≤ U := by linarith
  have hU : 0 < U := by linarith
  let x := stationAbscissa s U
  obtain ⟨h0, _, hx, hstep, hm⟩ := stationAbscissa_bounds hs h8 hsU
  have hn (k : ℕ) (hk : k < s) : 0 ≤ x k := by
    cases k with
    | zero => exact h0.ge
    | succ k => exact (hx k (by omega)).1
  have h1 : x (j.rev.val+1) ≤ 1/2 := (hx j.rev.val j.rev.isLt).2.2
  have hi := hn j.rev.val j.rev.isLt
  have hlen := stationLengthBounds (x := x) j.rev.isLt (hm j.rev.val j.rev.isLt)
    (by linarith only [hi, h1]) (by positivity : 0 ≤ (U^20)⁻¹)
  have low : (U^4)⁻¹ ≤ stationProjection x s j.rev.val := by
    simpa only [stationProjection, ite_eq_right j.rev.isLt.ne] using hstep j.rev.val j.rev.isLt
  obtain ⟨horizontal,incl,left,right⟩ := stepLength j h8 hsU
  exact normalFourLeg G (stepSite j) (extendedPosition s U) a U
    (stationLength x (U^20)⁻¹ s j.rev.val) (stationProjection x s j.rev.val) c h
    ord ext terminal hf normal (by linarith) (low.trans hlen.1) hlen.1 hlen.2 hcU ha hc₀ hh₀
    horizontal incl left right hc hh L A B
    ((Nat.cast_le.mpr hA).trans hr) ((Nat.cast_le.mpr hB).trans hr)

#print axioms normal_station_step
end Q484.Unnumbered20
