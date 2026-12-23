import JPackSevenReductionSource
open Q484.PackSeven CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Projection.ProjectiveChart
open Filter Topology
open scoped CategoryTheory.MonObj
namespace Q484.Main
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

theorem n7_recovery006_same_generic_fiber {R : Type*} [CommRing R]
    (π : R) (I J : Ideal R) :
    let f := algebraMap R (Localization.Away π)
    Ideal.map f J = Ideal.map f I ↔ JPGeoSatIdeal π J = JPGeoSatIdeal π I := by
  intro f
  constructor
  · intro h
    rw [JPGeoSatIdeal_eq_comap_map, JPGeoSatIdeal_eq_comap_map]
    exact congrArg (Ideal.comap f) h
  · intro h
    calc
      Ideal.map f J = Ideal.map f (JPGeoSatIdeal π J) := (n7_generic_fiber π J).symm
      _ = Ideal.map f (JPGeoSatIdeal π I) := congrArg (Ideal.map f) h
      _ = Ideal.map f I := n7_generic_fiber π I

theorem n7_recovery006_flat_closure {R : Type*} [CommRing R] (π : R) (I : Ideal R) :
    let f := algebraMap R (Localization.Away π)
    Ideal.map f (JPGeoSatIdeal π I) = Ideal.map f I ∧
      ∀ J : Ideal R, JPGeoSatIdeal π J = J →
        (Ideal.map f J = Ideal.map f I ↔ J = JPGeoSatIdeal π I) := by
  intro f
  refine ⟨n7_generic_fiber π I, ?_⟩
  intro J hJ
  exact (n7_recovery006_same_generic_fiber π I J).trans (by rw [hJ])

theorem n7_recovery006_dvr (model : N7ReductionCorpetInput) : N7DVRCorpetInput := by
  intro p hp L hL hzero halg hcomp hclosed dense K hK hKL M hfin hKM ht O coeffMap π hirr
  intro A I hI f hf hproj i j S D c x R z J hflat hclosedflat k q hq g P tors hj a ha he hlim
  exact model p L dense K M π hirr A I f hproj i j hflat hclosedflat
    (n7_recovery006_flat_closure (algebraMap O R π)
      (Ideal.span (Set.range (fun _ : Unit => z)))).1
    P tors hj a ha he
    (n7_reduction_of_chart D (n7_chart_inclusion c x) a he J q hq hlim)

theorem n7_recovery006_model (model : N7ReductionCorpetInput) : corpetModel :=
  n7_finite_extension_for_n40 (n7_recovery006_dvr model)

end Q484.Main
