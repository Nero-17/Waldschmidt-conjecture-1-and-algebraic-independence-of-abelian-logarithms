import JActualAppProbeMain
import JActualAppProbeGeometry
import JActualAppPositiveSum
import Q484.Spectral.StepLength

namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Q484.Perimeter Real
open scoped Classical

set_option maxHeartbeats 2600000 in
theorem actualProbeEdge29 {s : ℕ} {U : ℝ} {C H : Type} [Fintype C] [Fintype H]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) (j : Fin s)
    (c h : ℝ) (hc : 0 ≤ c) (hcU : c ≤ U) (hh : 0 ≤ h)
    (hcard : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (haux : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (W : Bool → Matrix H H ℂ) (A B : Matrix (C × H) (C × H) ℂ)
    (hA : (A.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹)
    (hB : (B.rank : ℝ) ≤ (Fintype.card C : ℝ) * Fintype.card H * (U^500)⁻¹) :
    f.cost (Bool × Bool) (fun i => extendedPosition s U (stepSite j i))
      (correctionTarget C H) (actualStep W A B) ≤
        edgeExpense s (stationAbscissa s U) U c h j.rev.val := by
  let z := fun i => extendedPosition s U (stepSite j i)
  let u := stationProjection (stationAbscissa s U) s j.rev.val
  let ℓ := stationLength (stationAbscissa s U) (U^20)⁻¹ s j.rev.val
  have net := targetGeometry completeOrdinaryTargetsN6 (fun _ ht => ht.1)
  obtain ⟨Q,a,hn⟩ := net.normal f hf (Bool × Bool) z
  obtain ⟨hl,hu0,hproj,hd,hscale⟩ := actualProbeGeometry29 hs hu hsu j hf hn
  have hU : 0 < U := by linarith
  have hl0 : 0 ≤ ℓ := (by positivity : 0 ≤ (U^4)⁻¹).trans hl
  have hu' : 0 ≤ u := hu0
  have he : 0 ≤ u*c + ℓ*h + ℓ*(U^100)⁻¹ := by positivity
  change f.cost (Bool × Bool) z (correctionTarget C H) (actualStep W A B) ≤
    u*c + ℓ*h + ℓ*(U^100)⁻¹
  by_cases hv : actualStep W A B = 0
  · rw [actualImageLog29 f hf z Q a hn _ _, hv, Q.zero]
    simpa [logb] using he
  refine le_trans (hn.placed (id : Bool × Bool → Bool × Bool) (correctionTarget C H)
    (actualStep W A B) hv).le ?_
  rcases hn.nonneg.eq_or_lt with ha | ha
  · rw [← ha, zero_mul]
    exact he
  obtain ⟨horiz,incl,left,right⟩ := stepLength j (by linarith : 8 ≤ U) hsu
  have hm := actualProbeMain29 Q id Function.surjective_id z a U ℓ u c h f hf hn
    (by linarith) hl hproj hd hcU ha hscale horiz incl left right hcard haux W A B hA hB
  rcases (Q.placedNonneg id (correctionTarget C H) (actualStep W A B)).eq_or_lt with hz | hp
  · rw [← hz]
    simpa [logb] using he
  rw [← log_le_log_iff hp (exp_pos _), log_exp, le_div_iff₀ ha, mul_comm _ a] at hm
  rw [← mul_div_assoc, div_le_iff₀ (log_pos (by norm_num : (1:ℝ) < 2))]
  exact hm

#print axioms actualProbeEdge29
end Q484.Spectral

