import JActualAppProbeNodeWire
import JActualAppProbeTerminal

namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 2000000

private theorem probeLastCardNonneg29 (D : Type) [Fintype D] :
    0 ≤ log (Fintype.card D) / log 2 := by
  by_cases h : Fintype.card D = 0
  · simp [h]
  apply div_nonneg _ (log_nonneg (by norm_num))
  apply log_nonneg
  exact_mod_cast Nat.one_le_iff_ne_zero.mpr h

theorem actualProbeLast29 {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
    (f : ProbeImage) (hf : targetImages completeOrdinaryTargetsN6 f)
    {Q : OrdinarySystem (ExtendedSites s)} {a : ℝ}
    (hs : 0 < s) (x : ℕ → ℝ) (U c h : ℝ)
    (hn : ProbeNormal f.cost (extendedPosition s U) Q a) (ha : 0 < a)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (hc : log (Fintype.card C) / log 2 ≤ c)
    (hh : log (Fintype.card H) / log 2 ≤ h)
    (hp : 0 ≤ stationProjection x s s)
    (hl : 0 ≤ stationLength x (U^20)⁻¹ s s)
    (dc : f.metric (extendedPosition s U (lastLegPlace hs false false))
        (extendedPosition s U (lastLegPlace hs false true)) ≤ stationProjection x s s)
    (dh : f.metric (extendedPosition s U (lastLegPlace hs true false))
        (extendedPosition s U (lastLegPlace hs true true)) ≤ stationLength x (U^20)⁻¹ s s) :
    Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (edgeExpense s x U c h s * log 2 / a) := by
  refine ProbeEvaluate.last (f := f) hn ha hs x U c h hl M R L ?_ ?_
  · rw [actualProbeNodeWire29 f hf (fun i => extendedPosition s U
        (lastLegPlace hs false i)) C]
    exact mul_le_mul dc hc (probeLastCardNonneg29 C) hp
  · rw [actualProbeNodeWire29 f hf (fun i => extendedPosition s U
        (lastLegPlace hs true i)) H]
    exact mul_le_mul dh hh (probeLastCardNonneg29 H) hl

#print axioms actualProbeLast29
end Q484.Spectral
