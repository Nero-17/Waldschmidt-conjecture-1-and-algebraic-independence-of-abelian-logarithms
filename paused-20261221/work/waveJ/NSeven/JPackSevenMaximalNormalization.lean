import JPackSevenUnitExtension
import JPackSevenNormalizedOverlap
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000

theorem n7_maximal_chart_normalization {p : ℕ} [Fact p.Prime] {L : Type}
    [NontriviallyNormedField L] [CharZero L] [NormedAlgebra ℚ_[p] L]
    [CompleteSpace L] [IsAlgClosed L] {R : Type} [CommRing R]
    {I K : Type} [Field K] (y : Spec (.of L) ⟶ space I K)
    (i j r : I) (hj : inChart y j) (hr : inChart y r)
    (a b : I → valuationSubring p L)
    (ha : ∀ k, (a k : L) = affineCoord y j hj k)
    (hb : ∀ k, (b k : L) = affineCoord y r hr k)
    (f : R →+* valuationSubring p L) (π z t : R) (ht : f t = a r) (hz : f z = a i) :
    let m := algebraMap R (Localization.Away t)
    ∃ F : Localization.Away t →+* valuationSubring p L, F.comp m = f ∧
      ∃ w : Localization.Away t, m t * w = 1 ∧ F (m z * w) = b i ∧
      n7_reduction_sup F (JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m z * w)))) =
        n7_reduction_sup f (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) := by
  intro m
  obtain ⟨u,hu,_,hn,hab⟩ := n7_chart_unit y j r hj hr a b ha hb
  obtain ⟨F,hF,_⟩ := n7_unit_extension f t ⟨u,hu.trans ht.symm⟩
  have he (x : R) : F (m x) = f x := DFunLike.congr_fun hF x
  have ht' : F (m t) = (u : valuationSubring p L) := (he t).trans (ht.trans hu.symm)
  have hnorm : ‖(F (m t) : L)‖ = 1 := by rw [ht']; exact hn
  obtain ⟨w,hw,hd⟩ := n7_overlap_normalized_distance π z t F hnorm
  refine ⟨F,hF,w,hw,?_,?_⟩
  · have hv : F w = (↑u⁻¹ : valuationSubring p L) := by
      apply mul_left_cancel₀ u.ne_zero
      rw [Units.mul_inv,← ht',← map_mul,hw,map_one]
    rw [map_mul,he,hz,hv,mul_comm]
    exact (hab i).2.1.symm
  · exact hd.trans (congrArg (fun g : R →+* valuationSubring p L =>
      n7_reduction_sup g (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z))))) hF)

end Q484.PackSeven
