import JPackSevenIdealDistance
open Q484.Main Q484.Geometry Filter Topology
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

theorem n7_change_generators (f : R →+* valuationSubring p L)
    {k m : ℕ} (q : Fin (k+1) → R) (s : Fin (m+1) → R)
    (h : Ideal.span (Set.range q) = Ideal.span (Set.range s)) :
    Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(f (q i) : L)‖) =
    Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(f (s i) : L)‖) :=
  (n7_distance_max f _ q h).symm.trans (n7_distance_max f _ s rfl)

theorem n7_distance_chart_limit {I : Type}
    (D : Ideal (MvPolynomial I (valuationSubring p L)))
    (φ : R →+* (MvPolynomial I (valuationSubring p L) ⧸ D))
    (a : ℕ → I → valuationSubring p L)
    (he : ∀ n, ∀ x ∈ D, MvPolynomial.aeval (a n) x = 0)
    (J : Ideal R) {k : ℕ} (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J) :
    Tendsto (fun n => n7_ideal_distance ((chartEval (a n) D (he n)).comp φ) J)
      atTop (𝓝 0) ↔
    Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
      (fun l => ‖(chartEval (a n) D (he n) (φ (q l)) : L)‖)) atTop (𝓝 0) := by
  have h (n : ℕ) := n7_distance_max ((chartEval (a n) D (he n)).comp φ) J q hq
  rw [show (fun n => n7_ideal_distance ((chartEval (a n) D (he n)).comp φ) J) =
    (fun n => Finset.univ.sup' Finset.univ_nonempty
      (fun l => ‖(chartEval (a n) D (he n) (φ (q l)) : L)‖)) from funext h]

end Q484.PackSeven
