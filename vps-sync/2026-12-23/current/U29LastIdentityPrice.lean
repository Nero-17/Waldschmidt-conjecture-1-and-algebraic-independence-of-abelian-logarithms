import Q484.Unnumbered20.NormalWire
import Q484.Spectral.PlacedLast

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 1800000 in
theorem u29_last_identity_price {s d : ℕ} {U a : ℝ}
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
      exp ((stationProjection (stationAbscissa s U) s s * c +
        stationLength (stationAbscissa s U) (U^20)⁻¹ s s * h) * log 2 / a) := by
  obtain ⟨hl,hr,_,_⟩ := lastGeometry hs hu hsU
  have left := normal_wire_bound ord hf normal ha (lastLegPlace hs false) C _ hl.le _ hc
  have right := normal_wire_bound ord hf normal ha (lastLegPlace hs true) H _ hr.le _ hh
  rw [← lastFactorRestriction hs M R L]
  refine (G.placeExplicit (lastPlace hs) (lastDim C H (EndIndex s d))
    (transferInput s d C H) _ _).trans ?_
  refine (G.placedMono (D := lastDim C H (EndIndex s d)) (E := lastDim C H (C × H))
    (lastPlace hs) (lastMaps L) lastWires).trans ?_
  rw [lastWires_product, placedLastProduct G hs]
  refine (mul_le_mul left.2 right.2 right.1 (exp_pos _).le).trans_eq ?_
  rw [← exp_add]
  exact congrArg Real.exp (by ring)

#print axioms u29_last_identity_price
end Q484.Unnumbered20
