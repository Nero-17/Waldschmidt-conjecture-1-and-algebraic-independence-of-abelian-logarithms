import Q484.Unnumbered20.NormalWire
import Q484.Spectral.PlacedLast

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem normal_last {s d : ℕ} {U a : ℝ}
    {C H : Type} [Fintype C] [Fintype H]
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    {targets : Set ImageTarget} (ord : ∀ T ∈ targets, T.ordinary)
    {f : ProbeImage} (hf : targetImages targets f)
    {G : OrdinarySystem (ExtendedSites s)}
    (normal : ProbeNormal f.cost (extendedPosition s U) G a) (ha : 0 < a)
    (c h : ℝ) (hc : (Fintype.card C : ℝ) ≤ exp (c * log 2))
    (hh : (Fintype.card H : ℝ) ≤ exp (h * log 2))
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ) :
    G.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (edgeExpense s (stationAbscissa s U) U c h s * log 2 / a) := by
  obtain ⟨hl,hr,_,hn⟩ := lastGeometry hs hu hsU
  refine lastFactorCost hs M R L (G.value (transferInput s d C H))
    (G.placed (lastPlace hs) (lastDim C H (EndIndex s d)))
    (G.placed (lastPlace hs) (lastDim C H (C × H)))
    (fun A => G.placed (lastLegPlace hs false) (fun _ => C) (fun y => A (y false) (y true)))
    (fun B => G.placed (lastLegPlace hs true) (fun _ => H) (fun y => B (y false) (y true)))
    (G.placeExplicit _ _ _) (G.placedMono _) (placedLastProduct G hs)
    (stationAbscissa s U) U c h a ha hn ?_ ?_
  · rw [mul_assoc _ c (log 2)]
    exact normal_wire_bound ord hf normal ha (lastLegPlace hs false) C _ hl.le _ hc
  · rw [mul_assoc _ h (log 2)]
    exact normal_wire_bound ord hf normal ha (lastLegPlace hs true) H _ hr.le _ hh

#print axioms normal_last
end Q484.Unnumbered20
