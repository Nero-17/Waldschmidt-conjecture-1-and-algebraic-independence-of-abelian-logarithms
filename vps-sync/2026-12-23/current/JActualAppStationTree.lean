import JActualAppStationLength
import JActualAppStationPath
import Q484.Spectral.StationEmbedding
import Q484.Spectral.Path
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem actualStationTree29 {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) :
    TreeSpan (chainPosition s U) Set.univ
      (1 + 2 * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)) := by
  have path := actualStationPath29 (chainPosition s U) (stationIndex29 s) (s+1)
    (stationIndexSimple29 s) (stationIndexCover29 s)
  obtain ⟨h0, hend, _, _, hm⟩ := stationAbscissa_bounds hs (by linarith : 8 ≤ U) hsu
  have edges := Finset.sum_congr (show Finset.range (s+1) = Finset.range (s+1) from rfl)
    (fun i hi => stationIndexLength29 hs hu hsu i (Finset.mem_range.mp hi))
  rw [edges, stationLengthSum _ _ _ ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2) h0 hend hm rfl] at path
  exact path

theorem actualStationWitness29 {s : ℕ} {U : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsu : (s : ℝ) ≤ U) :
    Function.Injective (chainPosition s U) ∧
      ∃ (inc : ChainSites s ↪ ChainSites s) (y : ChainSites s → ℝ × ℝ),
        (∀ j, y (inc j) = chainPosition s U j) ∧
        TreeSpan y Set.univ (1 + 2 * ((sqrt (1 + 4 * ((U^20)⁻¹)^2) - 1) / 2)) :=
  ⟨chainPosition_injective hs hu hsu, Function.Embedding.refl _, chainPosition s U,
    fun _ => rfl, actualStationTree29 hs hu hsu⟩

#print axioms actualStationWitness29
end Q484.Spectral

