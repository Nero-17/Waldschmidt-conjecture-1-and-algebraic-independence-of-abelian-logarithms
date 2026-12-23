import JActualAppProbeTransport
import Q484.Spectral.StationLast

namespace Q484.Spectral
open Q484.Tensor Real
open scoped Classical
noncomputable section
namespace ProbeEvaluate

variable {s d : ℕ} {C H : Type} [Fintype C] [Fintype H]
  {f : ProbeImage} {y : ExtendedSites s → ℝ × ℝ}
  {Q : OrdinarySystem (ExtendedSites s)} {a : ℝ}

set_option maxHeartbeats 1800000 in
theorem last (hn : ProbeNormal f.cost y Q a) (ha : 0 < a) (hs : 0 < s)
    (x : ℕ → ℝ) (U c h : ℝ) (hl : 0 ≤ stationLength x (U^20)⁻¹ s s)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (hp : f.cost Bool (fun i => y (lastLegPlace hs false i)) (fun _ => C)
      (fun z => wireEnd (z false) (z true)) ≤ stationProjection x s s * c)
    (hq : f.cost Bool (fun i => y (lastLegPlace hs true i)) (fun _ => H)
      (fun z => wireEnd (z false) (z true)) ≤ stationLength x (U^20)⁻¹ s s * h) :
    Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (edgeExpense s x U c h s * log 2 / a) := by
  refine lastFactorCost hs M R L (Q.value (transferInput s d C H))
    (Q.placed (lastPlace hs) (lastDim C H (EndIndex s d)))
    (Q.placed (lastPlace hs) (lastDim C H (C × H)))
    (fun A => Q.placed (lastLegPlace hs false) (fun _ => C) (fun z => A (z false) (z true)))
    (fun B => Q.placed (lastLegPlace hs true) (fun _ => H) (fun z => B (z false) (z true)))
    (Q.placeExplicit _ _ _) (Q.placedMono _) (placedLastProduct Q hs)
    x U c h a ha hl ?_ ?_
  · exact ⟨Q.placedNonneg _ _ _, probePlacedTransport29 (f := f) hn ha
      (lastLegPlace hs false) (fun _ => C) (fun z => wireEnd (z false) (z true))
      (stationProjection x s s * c) hp⟩
  · exact ⟨Q.placedNonneg _ _ _, probePlacedTransport29 (f := f) hn ha
      (lastLegPlace hs true) (fun _ => H) (fun z => wireEnd (z false) (z true))
      (stationLength x (U^20)⁻¹ s s * h) hq⟩

theorem lastZeroScale (hn : ProbeNormal f.cost y Q a) (ha : a = 0)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (hv : chainFactor M R L (.inr true) ≠ 0) :
    f.cost (ExtendedSites s) y (transferInput s d C H)
      (chainFactor M R L (.inr true)) = 0 := by
  rw [hn.value _ _ hv, ha, zero_mul]

end ProbeEvaluate
end
#print axioms ProbeEvaluate.last
#print axioms ProbeEvaluate.lastZeroScale
end Q484.Spectral
