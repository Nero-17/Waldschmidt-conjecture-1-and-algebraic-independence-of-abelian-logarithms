import JPackSevenChangeGenerators
open Q484.Main Q484.Geometry Filter Topology
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

def n7_reduction_sup (f : R →+* valuationSubring p L) (J : Ideal R) : ℝ :=
  sSup ((fun x => reductionDistance p L (f x : L) (f x).property) '' (J : Set R))

theorem n7_reduction_normalized (f : R →+* valuationSubring p L) (J : Ideal R) :
    n7_reduction_sup f J = n7_ideal_distance f J := by
  simp only [n7_reduction_sup,n7_ideal_distance,reductionDistance_eq]

theorem n7_reduction_range (f : R →+* valuationSubring p L) (J : Ideal R)
    {k : ℕ} (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J) :
    n7_reduction_sup f J ∈ Set.Icc (0 : ℝ) 1 := by
  rw [n7_reduction_normalized,n7_distance_max f J q hq]
  constructor
  · exact (norm_nonneg _).trans
      (Finset.le_sup' (fun i => ‖(f (q i) : L)‖) (Finset.mem_univ 0))
  · apply Finset.sup'_le
    exact fun i _ => (f (q i)).property

theorem n7_reduction_of_chart {I : Type}
    (D : Ideal (MvPolynomial I (valuationSubring p L)))
    (φ : R →+* (MvPolynomial I (valuationSubring p L) ⧸ D))
    (a : ℕ → I → valuationSubring p L)
    (he : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0)
    (J : Ideal R) {k : ℕ} (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J)
    (h : Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
      (fun l => ‖(chartEval (a n) D (he n) (φ (q l)) : L)‖)) atTop (𝓝 0)) :
    Tendsto (fun n => n7_reduction_sup ((chartEval (a n) D (he n)).comp φ) J)
      atTop (𝓝 0) := by
  simp only [n7_reduction_normalized]
  exact (n7_distance_chart_limit D φ a he J q hq).mpr h

end
end Q484.PackSeven
