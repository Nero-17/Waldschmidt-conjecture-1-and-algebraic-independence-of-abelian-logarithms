import Q484.Unnumbered20.SharedSaving

namespace Q484.Spectral
open Q484.Unnumbered20 Real
open scoped Classical

theorem actualSharedIdeal29 (s d t : ℕ) (U : ℝ) :
    (t : ℝ) * ((∑ i ∈ Finset.range s,
      idealStation (U^20)⁻¹ (stationAbscissa s U (i+1))) + log d / log 2) ≤
      ∑ j : SharedEdge s t, (log (Fintype.card (edgeAlphabet d j)) / log 2) *
        Q484.Tensor.δ (chainPosition s U '' edgeSupport j) :=
  (shared_station_weight s d t U).symm.le

#print axioms actualSharedIdeal29
end Q484.Spectral
