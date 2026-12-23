import Q484Recovery019
import JPackSevenUnitExtension
import JPackSevenNormalizedOverlap
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3000000

theorem n7_recovery021_normalized {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {I K O R : Type} [Field K] [CommRing O] [CommRing R] (ι : O →+* valuationSubring p L)
    (Y : Set (Spec (.of L) ⟶ space I K)) (y : Spec (.of L) ⟶ space I K) (hy : y ∈ Y)
    (i j r : I) (hj : inChart y j) (f : R →+* valuationSubring p L) (π : R) (z : I → R)
    (ha : ∀ k, (f (z k) : L) = affineCoord y j hj k) (ht : ‖(f (z r) : L)‖ = 1) :
    let m := algebraMap R (Localization.Away (z r))
    ∃ (hr : inChart y r) (F : Localization.Away (z r) →+* valuationSubring p L)
      (w : Localization.Away (z r)), F.comp m = f ∧ m (z r) * w = 1 ∧
      (∀ k, (F (m (z k) * w) : L) = affineCoord y r hr k) ∧
      n7_reduction_sup F (JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m (z i) * w)))) =
        n7_reduction_sup f (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z i)))) := by
  intro m
  obtain ⟨hr,b,u,_,hu,_,_,_,_⟩ := n7_unit_overlap019 ι Y y hy j r hj (fun k => f (z k)) ha ht
  obtain ⟨F,hF,_⟩ := n7_unit_extension f (z r) ⟨u,hu⟩
  have he (x : R) : F (m x) = f x := DFunLike.congr_fun hF x
  have norm : ‖(F (m (z r)) : L)‖ = 1 := by rw [he,ht]
  obtain ⟨w,hw,hdis⟩ := n7_overlap_normalized_distance π (z i) (z r) F norm
  refine ⟨hr,F,w,hF,hw,?_,?_⟩
  · intro k
    have hmul : (f (z r) : L) * (F w : L) = 1 := by
      have h := congrArg F hw
      rw [map_mul,he,map_one] at h
      exact congrArg (fun t : valuationSubring p L => (t : L)) h
    rw [map_mul,he]
    change (f (z k) : L) * (F w : L) = _
    rw [ha k,affineCoord_mul y j r hj hr k,← ha r,mul_comm (f (z r) : L),mul_assoc,hmul,mul_one]
  · rw [← hF]
    exact hdis
end Q484.PackSeven
