import JPackSevenReductionSource
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_recovery007_normalization
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] (J : Ideal R) {k : ℕ}
    (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J)
    (F : ℕ → R →+* valuationSubring p L) :
    (∀ n, n7_reduction_sup (F n) J ∈ Set.Icc (0 : ℝ) 1 ∧
      ∃ i, n7_reduction_sup (F n) J = ‖(F n (q i) : L)‖) ∧
    (Tendsto (fun n => n7_reduction_sup (F n) J) atTop (𝓝 0) ↔
      Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
        (fun i => ‖(F n (q i) : L)‖)) atTop (𝓝 0)) := by
  have h (n : ℕ) : n7_reduction_sup (F n) J =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(F n (q i) : L)‖) :=
    (n7_reduction_normalized (F n) J).trans (n7_distance_max (F n) J q hq)
  constructor
  · intro n
    obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty
      (fun i => ‖(F n (q i) : L)‖)
    exact ⟨n7_reduction_range (F n) J q hq,i,(h n).trans hi⟩
  · simp only [h]

theorem n7_recovery007_dvr (model : N7ReductionCorpetInput) : N7DVRCorpetInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht O coeffMap π hirr
  intro A I hI f hf hproj i j S D c x R z J hflat hclosedflat k q hq g P tors hj a ha he hlim
  let F := fun n => (chartEval (a n) D (he n)).comp (n7_chart_inclusion c x)
  exact model p L dense K M π hirr A I f hproj i j hflat hclosedflat
    (n7_generic_fiber (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z))))
    P tors hj a ha he ((n7_recovery007_normalization J q hq F).2.mpr hlim)

theorem n7_recovery007_model (model : N7ReductionCorpetInput) : corpetModel :=
  n7_finite_extension_for_n40 (n7_recovery007_dvr model)

end Q484.Main
