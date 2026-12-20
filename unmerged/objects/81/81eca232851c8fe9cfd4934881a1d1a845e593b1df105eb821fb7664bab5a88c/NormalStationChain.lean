import Q484.Unnumbered20.NormalLast
import Q484.Unnumbered20.NormalStationStep
import Q484.Unnumbered20.NormalExtend
import Q484.Spectral.RepeatedChainBound
namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 3000000 in
theorem normal_station_chain {s r d t : ℕ} {U a : ℝ}
    {C H : Type} [Fintype C] [Fintype H] [DecidableEq C] [DecidableEq H]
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
    (M : (Fin s → Fin 2) → ℕ → Matrix H H ℂ)
    (B : (Fin s → Fin 2) → ℕ → Matrix (C × H) (C × H) ℂ)
    (R : Matrix (C × H) (EndIndex s d) ℂ) (L : Matrix (EndIndex s d) (C × H) ℂ)
    (bit : ∀ (i : Fin s) (w w' : Fin s → Fin 2), w i = w' i →
      M w i.val = M w' i.val ∧ B w i.val = B w' i.val)
    (rank : ∀ w (i : Fin s), (B w i.val).rank ≤ r) :
    G.value (extendedBasis s d t) (extendTensor (chainOutput (fun w j =>
      Matrix.kronecker (1 : Matrix C C ℂ) (M w j) + B w j) R L)) ≤
      exp ((t * ∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val) * log 2 / a) := by
  let b := transferInput s d C H
  let cost := edgeExpense s (stationAbscissa s U) U c h
  have aux := repeatedChainBound M B R L bit rank
    (fun V : SiteTensor s d t => G.value (extendedBasis s d t) (extendTensor V))
    (G.value (extendedBasis s d t)) (fun _ => rfl)
    (G.value (fun i => Fin t × (Fin s ⊕ Bool) → b i)) (G.value b)
    (G.mono _ _) (G.mult (Fin t × (Fin s ⊕ Bool)) (fun _ => b))
    (G.nonneg _) (G.value (fun _ => Unit)) (G.mono _ _) (G.unit 1 one_ne_zero)
    (fun j => G.placed (stepSite j) (correctionTarget C H))
    (fun j => G.placeExplicit (stepSite j) (correctionTarget C H) b)
    cost a (t * ∑ i : Fin (s+1), cost i.val) 0 ha
    (normal_station_step hs hu hsU ord ext terminal hf normal ha c h hc₀ hh₀ hcU hc hh hr)
    (by simp) (normal_last hs hu hsU ord hf normal ha c h hc hh _ R L)
  simpa only [mul_zero, zero_div, sub_zero] using aux

#print axioms normal_station_chain
end Q484.Unnumbered20
