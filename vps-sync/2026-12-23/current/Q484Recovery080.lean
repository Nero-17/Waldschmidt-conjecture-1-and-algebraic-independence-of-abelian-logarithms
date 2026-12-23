import Q484Recovery059
import JActualAppNodeSaving
import JActualAppNodePositive
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real
open scoped Classical
set_option maxHeartbeats 3000000

theorem n080_station_positive {s d t : ℕ} {C H : Type} [Fintype C] [Fintype H]
    [DecidableEq C] [DecidableEq H] {U c h data w : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hdim : c + h ≤ (s : ℝ) + data + (U^100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2*h)
    (hideal : (t : ℝ) * ((∑ i ∈ Finset.range s,
      idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + data) ≤ w)
    (M : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (Q : OrdinarySystem (ExtendedSites s)) (a : ℝ) (ha : 0 < a)
    (f : ProbeImage) (y : ExtendedSites s → ℝ × ℝ) (hn : ProbeNormal f.cost y Q a)
    (hv : chainOutput (t := t) M R L ≠ 0) :
    let cost := edgeExpense s (stationAbscissa s U) U c h
    let γ := (sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2
    Q.value (transferInput s d C H) (chainFactor M R L (.inr true)) ≤
      exp (cost s * log 2 / a) →
    (∀ j : Fin s, Q.value (transferInput s d C H) (chainFactor M R L (.inl j)) ≤
      exp (cost j.rev.val * log 2 / a)) →
    TreeSpan (chainPosition s U) Set.univ (1 + 2*γ) ∧
    (t : ℝ) * ((∑ i : Fin (s+1), cost i.val) + γ / 2) ≤ w ∧
    f.cost (ChainSites s) (fun i => y (.inl i)) (siteBasis s d t) (chainOutput M R L) ≤
      w - t * γ / 2 := by
  intro cost γ last step
  have saving := actualNodeSaving29 hs (by linarith : 8 ≤ U) hsize hdim hgap hideal
  exact ⟨(stationActual059 hs hu hsize).2.2.2,saving,
    actualNodePositive29 M R L Q cost a w γ ha last step saving f y hn hv⟩
end Q484.Spectral
