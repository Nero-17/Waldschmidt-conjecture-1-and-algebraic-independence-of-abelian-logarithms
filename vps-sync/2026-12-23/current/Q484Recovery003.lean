import JPackSevenActualChart
import JPackSevenReductionSup
open Q484.Main Q484.Geometry Filter Topology
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false

theorem n7_recovery003_chart_max
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] (f : ℕ → R →+* valuationSubring p L)
    (J : Ideal R) {k : ℕ} (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J) :
    (∀ n, n7_reduction_sup (f n) J =
      Finset.univ.sup' Finset.univ_nonempty (fun l => ‖(f n (q l) : L)‖)) ∧
    (Tendsto (fun n => n7_reduction_sup (f n) J) atTop (𝓝 0) ↔
      Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun l => ‖(f n (q l) : L)‖)) atTop (𝓝 0)) := by
  have h (n : ℕ) := (n7_reduction_normalized (f n) J).trans (n7_distance_max (f n) J q hq)
  exact ⟨h, by simp only [h]⟩

theorem n7_recovery003_chart_model (model : N7ChartCorpetInput) : corpetModel :=
  n7_ring_for_n40 (n7_ring_of_actual_chart model)
end Q484.PackSeven
