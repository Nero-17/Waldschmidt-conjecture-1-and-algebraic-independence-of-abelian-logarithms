import JActualAppStationBounds
import JActualAppStationTree
namespace Q484.Spectral
open Q484.Unnumbered20 Q484.Tensor Q484.Perimeter Q484.OneEquation Real

theorem stationActual059 {s : ℕ} {U : ℝ} (hs : 0 < s) (hu : 40 ≤ U)
    (hsu : (s : ℝ) ≤ U) :
    let p := fun i => chainPosition s U (stationIndex29 s i)
    (∀ i ≤ s+1, |(p i).2| ≤ (U^20)⁻¹) ∧
    (∀ i ∈ Finset.range (s+1), 2*(U^20)⁻¹ ≤ cartesianLength (p i) (p (i+1))) ∧
    (∑ i ∈ Finset.range (s+1), cartesianLength (p i) (p (i+1)) =
      1 + 2*((sqrt (1+4*((U^20)⁻¹)^2)-1)/2)) ∧
    TreeSpan (chainPosition s U) Set.univ (1 + 2*((sqrt (1+4*((U^20)⁻¹)^2)-1)/2)) := by
  intro p
  have line : ∀ i ≤ s, p i = (stationAbscissa29 s U i, 2*(U^20)⁻¹*stationAbscissa29 s U i) := by
    intro i hi
    cases i with
    | zero => simp [p,stationIndex29,chainPosition,stationAbscissa29]
    | succ k =>
      unfold p
      rw [stationIndex29,dif_pos (show k < s by omega)]
      rfl
  have finish : p (s+1) = (1,0) := by simp [p,stationIndex29,chainPosition]
  obtain ⟨height,sep,total⟩ := actualStationBounds29 p s U hs hsu (by linarith) line finish
  refine ⟨height,sep,total,?_⟩
  have tree := actualStationPath29 (chainPosition s U) (stationIndex29 s) (s+1)
    (stationIndexSimple29 s) (stationIndexCover29 s)
  unfold p at total
  rw [total] at tree
  exact tree
#print axioms stationActual059
end Q484.Spectral
