import JActualAppProbeLast
import JActualAppNodePositive
namespace Q484.Spectral
open Q484.Tensor Q484.Unnumbered20 Real
open scoped Classical
set_option maxHeartbeats 2000000

theorem recovery085 {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H]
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
        (extendedPosition s U (lastLegPlace hs true true)) ≤ stationLength x (U^20)⁻¹ s s)
    (w γ : ℝ)
    (step : ∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (edgeExpense s x U c h j.rev.val * log 2 / a))
    (saving : (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s x U c h i.val) + γ / 2) ≤ w)
    (hv : chainOutput (t := t) M R L ≠ 0) :
    Q.value (transferInput s d C H) (chainFactor M R L (.inr false)) ≤ 1 ∧
    Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (edgeExpense s x U c h s * log 2 / a) ∧
    f.cost (ChainSites s) (fun i => extendedPosition s U (.inl i))
      (siteBasis s d t) (chainOutput M R L) ≤ w - t * γ / 2 := by
  have last := actualProbeLast29 f hf hs x U c h hn ha M R L hc hh hp hl dc dh
  exact ⟨endpointFactorCost M R L (Q.value (transferInput s d C H))
    (Q.value (fun _ => Unit)) (Q.mono _ _) (Q.unit _ one_ne_zero),last,
    actualNodePositive29 M R L Q (edgeExpense s x U c h) a w γ ha last step saving
      f (extendedPosition s U) hn hv⟩
#print axioms recovery085
end Q484.Spectral
