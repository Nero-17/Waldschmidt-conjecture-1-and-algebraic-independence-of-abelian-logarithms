import JPackSevenReductionSup
import JMGeoChartActual
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

theorem n7_reduction_zero (f : R →+* valuationSubring p L) (J : Ideal R) :
    n7_reduction_sup f J = 0 ↔ ∀ x ∈ J, f x = 0 := by
  rw [n7_reduction_normalized,n7_ideal_distance]
  constructor
  · intro h x hx
    have hle : ‖(f x : L)‖ ≤ 0 := by
      rw [← h]
      apply le_csSup _ (show ‖(f x : L)‖ ∈ (fun t => ‖(f t : L)‖) '' (J : Set R)
        from ⟨x,hx,rfl⟩)
      refine ⟨1,?_⟩
      rintro _ ⟨y,_,rfl⟩
      exact (f y).property
    exact Subtype.ext (norm_eq_zero.mp (le_antisymm hle (norm_nonneg _)))
  · intro h
    apply IsGreatest.csSup_eq
    constructor
    · exact ⟨0,J.zero_mem,by simp⟩
    · rintro _ ⟨x,hx,rfl⟩
      simp [h x hx]

theorem n7_saturated_zero (f : R →+* valuationSubring p L) (t z : R) (ht : f t ≠ 0) :
    n7_reduction_sup f (JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z)))) = 0 ↔
      f z = 0 := by
  rw [n7_reduction_zero]
  constructor
  · intro h
    apply h z
    refine ⟨0,?_⟩
    rw [pow_zero,one_mul]
    exact Ideal.subset_span (show z ∈ Set.range (fun _ : Unit => z) from ⟨(),rfl⟩)
  · intro hz x hx
    obtain ⟨n,hn⟩ := hx
    have hle : Ideal.span (Set.range (fun _ : Unit => z)) ≤ RingHom.ker f := by
      apply Ideal.span_le.mpr
      rintro _ ⟨_,rfl⟩
      exact hz
    have he : f (t ^ n * x) = 0 := hle hn
    rw [map_mul,map_pow] at he
    exact (mul_eq_zero.mp he).resolve_left (pow_ne_zero n ht)

theorem n7_zero_off_chart {I K : Type} [Field K]
    (y : Spec (.of L) ⟶ space I K) (i j : I) (hj : inChart y j)
    (f : R →+* valuationSubring p L) (t z : R) (ht : f t ≠ 0)
    (hz : (f z : L) = affineCoord y j hj i) :
    n7_reduction_sup f (JPGeoSatIdeal t (Ideal.span (Set.range (fun _ : Unit => z)))) = 0 ↔
      ¬ inChart y i := by
  have hi : affineCoord y j hj i ≠ 0 ↔ inChart y i := by
    exact affineCoord_ne y j hj i
  rw [n7_saturated_zero f t z ht,← hi,← hz]
  simp only [ne_eq,not_not]
  exact ⟨fun h => congrArg (fun a : valuationSubring p L => (a : L)) h,fun h => Subtype.ext h⟩

end Q484.PackSeven
