import Q484.Spectral.PlanarInput
import Q484.TraceFull.AsymDims

namespace Q484.HeightGrid
open Q484.Spectral Q484.Criterion Q484.Tensor Q484.Upper Real

set_option maxHeartbeats 2600000 in
theorem cm_station_price {Γ : Type*} (P : PlanarInput Γ)
    {Rep Core : Type} [Fintype Rep] [Fintype Core]
    {A s d U ρ t : ℕ} (ha : 0 < A) (hi : 0 < Fintype.card Rep)
    (hh : 0 < Fintype.card Core) (hd : 0 < d) (hu : 40 ≤ U) (hs : 0 < s)
    (ht : (t : ℝ) ≤ 2 * (U : ℝ)^100)
    (size : (s : ℝ) + logb 2 d ≤ (U : ℝ)/2)
    (vol : logb 2 ((A:ℝ)*Fintype.card Rep*Fintype.card Core) ≤
      (s:ℝ) + logb 2 d + 1/(U:ℝ)^201)
    (gap : 7 + 600 * logb 2 U ≤ (s:ℝ) - logb 2 A - 2 * logb 2 (Fintype.card Core))
    (rank : (ρ:ℝ) / ((A:ℝ)*Fintype.card Rep*Fintype.card Core) ≤ ((U:ℝ)^500)⁻¹) :
    ∃ (family : StationFamily s (U:ℝ) Γ) (r : ℕ) (C aux : ℝ),
      0 < r ∧ log d / log 2 ≤ U ∧ (t : ℝ) ≤ 2 * (U:ℝ)^100 ∧
      family.diagonals d t ∧ family.comparison d t ∧
      (∀ p q r v, cartesianLength q r ≤ family.Δ {p,q,r,v}) ∧
      (∀ p q r v, family.Δ {p,q,r,v} ≤
        cartesianLength p q + cartesianLength q r + cartesianLength r v) ∧
      family.localExtension ∧ family.wireValues ∧
      C + aux ≤ (s:ℝ) + log d / log 2 + ((U:ℝ)^100)⁻¹ ∧ 1 ≤ (s:ℝ) - 2*aux ∧
      C ≤ (U:ℝ) ∧ 0 ≤ C ∧ 0 ≤ aux ∧
      (Fintype.card (Fin r × Rep) : ℝ) ≤ exp (C * log 2) ∧
      (Fintype.card (Fin (packingBound A r s) × Core) : ℝ) ≤ exp (aux * log 2) ∧
      (ρ:ℝ) ≤ (Fintype.card (Fin r × Rep) : ℝ) *
        Fintype.card (Fin (packingBound A r s) × Core) * ((U:ℝ)^500)⁻¹ := by
  obtain ⟨r,C,aux,hr,hc,haux,hcu,hdim,hgap,card,pack,hrank⟩ :=
    Q484.TraceFull.node_dimensions (I := Rep) (H := Core) ha hi hh hd (by omega : 2 ≤ U)
      size vol gap rank
  have hu' : 40 ≤ (U:ℝ) := by exact_mod_cast hu
  have hlog : 0 ≤ logb 2 d := div_nonneg
    (log_nonneg (by exact_mod_cast (show 1 ≤ d from hd))) (log_pos (by norm_num)).le
  have hsu : (s:ℝ) ≤ U := by linarith
  have hdu : logb 2 d ≤ U := by linarith [Nat.cast_nonneg (α := ℝ) s]
  let family := P.stations hs hu' hsu
  exact ⟨family,r,C,aux,hr,hdu,ht,family.diagonals_of_whole P.shared d t,
    family.comparison_of_whole P.comparison hd t,P.lower,P.tree,
    family.localExtension_of_supportLaw P.support,family.wireValues_of_allWires P.binary,
    hdim,hgap,hcu,hc,haux,card,pack,hrank⟩

end Q484.HeightGrid
