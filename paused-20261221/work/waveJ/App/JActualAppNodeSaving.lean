import Q484.Spectral.NetworkSaving
import Q484.Spectral.StationAbscissa
namespace Q484.Spectral
open Real

theorem actualNodeSaving29 {s t : ℕ} {U c h data w : ℝ}
    (hs : 0 < s) (hu : 8 ≤ U) (hsize : (s : ℝ) ≤ U)
    (hdim : c + h ≤ (s : ℝ) + data + (U^100)⁻¹) (hgap : 1 ≤ (s : ℝ) - 2*h)
    (hideal : (t : ℝ) * ((∑ i ∈ Finset.range s,
      idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + data) ≤ w) :
    (t : ℝ) * ((∑ i : Fin (s+1), edgeExpense s (stationAbscissa s U) U c h i.val) +
      ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) / 2) ≤ w := by
  obtain ⟨h0,hend,hx,_,hmono⟩ := stationAbscissa_bounds hs hu hsize
  exact networkSaving s t (stationAbscissa s U) U c h _ data w hu hsize rfl
    h0 hend hx hmono hdim hgap hideal

#print axioms actualNodeSaving29
end Q484.Spectral
