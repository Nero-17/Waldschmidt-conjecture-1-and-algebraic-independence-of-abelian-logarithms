import Q484.Spectral.IncidentSupport
import Q484.Tensor.ProjectionPlanar
import Q484.Spectral.NetworkSaving

namespace Q484.Unnumbered20
open Q484.Spectral Q484.Tensor Real
open scoped Classical
set_option maxHeartbeats 1800000

theorem shared_station_weight (s d t : ℕ) (U : ℝ) :
    (∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
      δ (chainPosition s U '' edgeSupport j)) =
      (t : ℝ) * ((∑ i ∈ Finset.range s,
        idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + log d / log 2) := by
  have h2 := (log_pos (show (1 : ℝ) < 2 by norm_num)).ne'
  have pair := (halfPerimeter_values δ δ_pair δ_triple 0 0).1
  have triple := fun x => (halfPerimeter_values δ δ_pair δ_triple (U^20)⁻¹ x).2
  rw [Fintype.sum_prod_type]
  have each (k : Fin t) :
      (∑ i : Option (Fin s), (log (Fintype.card (edgeAlphabet d (k,i))) / log 2) *
        δ (chainPosition s U '' edgeSupport (k,i))) =
      (∑ i ∈ Finset.range s, idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + log d / log 2 := by
    rw [Fintype.sum_option, edgeSupport_image_none, edgeAlphabet_card_none, pair, mul_one]
    simp only [edgeSupport_image_some, edgeAlphabet_card_some, Nat.cast_ofNat, div_self h2,
      one_mul, triple]
    rw [← Fin.sum_univ_eq_sum_range (fun i => idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) s]
    exact add_comm _ _
  simp only [each, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem shared_station_saving {s d t : ℕ} {U c h γ : ℝ}
    (hs : 0 < s) (hu : 8 ≤ U) (hsU : (s : ℝ) ≤ U)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (hdim : c + h ≤ (s : ℝ) + log d / log 2 + (U ^ 100)⁻¹)
    (hgap : 1 ≤ (s : ℝ) - 2 * h) :
    (t : ℝ) * (∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val) ≤
      (∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
        δ (chainPosition s U '' edgeSupport j)) - t * γ / 2 := by
  obtain ⟨h0,hend,hx,_,hm⟩ := stationAbscissa_bounds hs hu hsU
  rw [shared_station_weight, le_sub_iff_add_le, mul_div_assoc, ← mul_add]
  exact networkSaving s t _ U c h γ (log d / log 2) _ hu hsU hg h0 hend hx hm hdim hgap le_rfl

#print axioms shared_station_weight
#print axioms shared_station_saving
end Q484.Unnumbered20
