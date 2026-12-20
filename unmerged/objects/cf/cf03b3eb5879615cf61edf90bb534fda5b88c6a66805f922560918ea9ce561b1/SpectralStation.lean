import Q484.Criterion.StationObjective
import Q484.Stopping.PhysicalStationProbe

namespace Q484.JointCrystal
open Q484.Criterion Q484.Spectral Q484.Tensor Real
open scoped Classical

set_option maxHeartbeats 3200000 in
theorem curve_station_spectral {Γ : Type*} [Nonempty Γ] {s d t : ℕ} {U γ tol Dhalf : ℝ}
    (F : StationFamily s U Γ) (hd : 0 < d) (hdU : log d / log 2 ≤ U)
    (ht : (t : ℝ) ≤ 2 * U ^ 100) (hc : 0 < (t : ℝ))
    (diag : F.diagonals d t) (atg : F.comparison d t)
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (htol : 0 ≤ tol) (hD : 0 < Dhalf)
    (budget : ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1) :
    exactComparison (identityPower s d t) (stationObjective F d t) F.scale F.scale ∧
    (1 + γ) * s + log d / log 2 - 4 * γ * (U^3)⁻¹ * s ≤
      stationObjective F d t (identityPower s d t) / (t : ℝ) ∧
    0 ≤ γ ∧
    (U ^ 100)⁻¹ + (1 + 2 * γ) * (U ^ 100)⁻¹ + 4 * γ * (U ^ 3)⁻¹ * s ≤ γ / 2 ∧
    ((3 / log 2) * tol + Dhalf⁻¹) * (stationObjective F d t (identityPower s d t) +
      F.scale * (log (Fintype.card (ChainEntries s d t)) / log 2)) ≤ 1 := by
  have hu : 8 ≤ U := by linarith only [F.hu]
  obtain ⟨hγ, slack⟩ := stationSlack hu F.hsU hg
  refine ⟨?_, ?_, hγ, slack, stationObjective_smallness F d t hd hdU ht diag atg htol hD budget⟩
  · refine imageComparison F.chain _ F.scale ?_ atg
    rw [stationDiameter F.hs F.hu F.hsU]
    exact (planeScaleInterval F.hs F.hu F.hsU F.Δ F.hull F.triple).1
  · rw [le_div_iff₀ hc, mul_comm]
    exact (mul_le_mul_of_nonneg_left (idealStationSum (stationAbscissa s U) s _ γ
      (log d / log 2) _ hg (stationAbscissa_bounds F.hs hu F.hsU).2.2.1) hc.le).trans
      (stationObjective_bounds F d t hd hdU ht diag atg).2.1

set_option maxHeartbeats 3200000 in
theorem curve_probe_spectral (targets : Set ImageTarget)
    (ordinary : ∀ T ∈ targets, ProbeTargetData T)
    (separated : ∀ T ∈ targets, ∀ a b, T.dist a b ≤ 0 → a = b)
    (extend : ∀ T ∈ targets, ∀ (s : Set (ℝ × ℝ)), s.Finite → ∀ y : ↥s → T.Y,
      (∀ i j, T.dist (y i) (y j) ≤ cartesianLength i.val j.val) →
      ∃ p : ℝ × ℝ → T.Y, (∀ i : ↥s, p i.val = y i) ∧
        ∀ u v, T.dist (p u) (p v) ≤ cartesianLength u v)
    (law : ProbeFlatLaw) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    {s d t : ℕ} {U γ tol Dhalf : ℝ}
    (hs : 0 < s) (hu : 40 ≤ U) (hsU : (s : ℝ) ≤ U)
    (hd : 0 < d) (hdU : log d / log 2 ≤ U)
    (ht : (t : ℝ) ≤ 2 * U ^ 100) (hc : 0 < (t : ℝ))
    (hg : γ = (sqrt (1 + 4 * ((U ^ 20)⁻¹)^2) - 1) / 2)
    (htol : 0 ≤ tol) (hD : 0 < Dhalf)
    (budget : ((3 / log 2) * tol + Dhalf⁻¹) * U^102 ≤ 1) :
    Nonempty (ProbeIndex Q484.Tensor.δ) ∧
    ∃ F : StationFamily s U (ProbeIndex Q484.Tensor.δ),
      exactComparison (identityPower s d t) (stationObjective F d t) F.scale F.scale ∧
      (1 + γ) * s + log d / log 2 - 4 * γ * (U^3)⁻¹ * s ≤
        stationObjective F d t (identityPower s d t) / (t : ℝ) ∧
      0 ≤ γ ∧
      (U ^ 100)⁻¹ + (1 + 2 * γ) * (U ^ 100)⁻¹ + 4 * γ * (U ^ 3)⁻¹ * s ≤ γ / 2 ∧
      ((3 / log 2) * tol + Dhalf⁻¹) * (stationObjective F d t (identityPower s d t) +
        F.scale * (log (Fintype.card (ChainEntries s d t)) / log 2)) ≤ 1 ∧
      (∀ p q r v, cartesianLength q r ≤ F.Δ {p,q,r,v}) ∧
      (∀ p q r v, F.Δ {p,q,r,v} ≤
        cartesianLength p q + cartesianLength q r + cartesianLength r v) ∧
      F.localExtension ∧ F.wireValues := by
  let P := probeSmallPlanar targets ordinary
    (fun T ht => probeFiniteExtension T (separated T ht) (extend T ht)) law flux seed
  letI := P.inhabitedSystems
  let F := P.stations hs hu hsU
  obtain ⟨cmp, lower, hγ, slack, small⟩ := curve_station_spectral F hd hdU ht hc
    (F.diagonals_of_whole P.shared d t) (F.comparison_of_whole P.comparison hd t)
    hg htol hD budget
  exact ⟨P.inhabitedSystems, F, cmp, lower, hγ, slack, small, P.lower, P.tree,
    F.localExtension_of_supportLaw P.support, F.wireValues_of_allWires P.binary⟩

end Q484.JointCrystal
#print axioms Q484.JointCrystal.curve_probe_spectral
