import JPackSevenReductionSource
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_recovery004_generator_limit
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R] {k m : ℕ}
    (q : Fin (k+1) → R) (s : Fin (m+1) → R)
    (h : Ideal.span (Set.range q) = Ideal.span (Set.range s))
    (F : ℕ → R →+* valuationSubring p L) :
    (fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(F n (q i) : L)‖)) =
    (fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(F n (s i) : L)‖)) :=
  funext fun n => n7_change_generators (F n) q s h

theorem n7_recovery004_dvr (model : N7ReductionCorpetInput) : N7DVRCorpetInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht O coeffMap π hirr
  intro A I hI f hf hproj i j S D c x R z J hflat hclosedflat k q hq g P tors hj a ha he hlim
  let F := fun n => (chartEval (a n) D (he n)).comp (n7_chart_inclusion c x)
  let s : Fin (k+1) → R := fun t => q (Fin.rev t)
  have hs : Ideal.span (Set.range s) = J := by
    have hr : Set.range s = Set.range q := by
      ext y
      constructor
      · rintro ⟨t,rfl⟩
        exact ⟨Fin.rev t,rfl⟩
      · rintro ⟨t,rfl⟩
        exact ⟨Fin.rev t,by simp [s]⟩
    rw [hr,hq]
  have hnew : Tendsto (fun n => Finset.univ.sup' Finset.univ_nonempty
      (fun l => ‖(F n (s l) : L)‖)) atTop (𝓝 0) := by
    rw [← n7_recovery004_generator_limit q s (hq.trans hs.symm) F]
    exact hlim
  exact model p L dense K M π hirr A I f hproj i j hflat hclosedflat
    (n7_generic_fiber (algebraMap O R π) (Ideal.span (Set.range (fun _ : Unit => z))))
    P tors hj a ha he
    (n7_reduction_of_chart D (n7_chart_inclusion c x) a he J s hs hnew)

theorem n7_recovery004_model (model : N7ReductionCorpetInput) : corpetModel :=
  n7_finite_extension_for_n40 (n7_recovery004_dvr model)

end Q484.Main
