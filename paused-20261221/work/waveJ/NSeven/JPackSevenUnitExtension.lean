import JPackSevenChartUnit
import JPackSevenLocalizeDistance
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Main Q484.Projection.ProjectiveChart
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

theorem n7_unit_extension (f : R →+* valuationSubring p L) (t : R) (ht : IsUnit (f t)) :
    ∃! F : Localization.Away t →+* valuationSubring p L,
      F.comp (algebraMap R (Localization.Away t)) = f := by
  have hs : ∀ s : Submonoid.powers t, IsUnit (f s.val) := by
    rintro ⟨d,hd⟩
    obtain ⟨n,rfl⟩ := hd
    change IsUnit (f (t ^ n))
    rw [map_pow]
    exact ht.pow n
  let F : Localization.Away t →+* valuationSubring p L :=
    IsLocalization.lift (M := Submonoid.powers t) (g := f) hs
  have hf (x : R) : F (algebraMap R (Localization.Away t) x) = f x := by
    unfold F
    rw [IsLocalization.lift_eq]
  refine ⟨F,RingHom.ext hf,?_⟩
  intro G hG
  have hg (x : R) : G (algebraMap R (Localization.Away t) x) = f x :=
    DFunLike.congr_fun hG x
  apply RingHom.ext
  intro y
  obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj (Submonoid.powers t) y
  change y * algebraMap R (Localization.Away t) b.val =
    algebraMap R (Localization.Away t) a at hab
  apply mul_right_cancel₀ (hs b).ne_zero
  calc
    G y * f b.val = G (y * algebraMap R (Localization.Away t) b.val) := by rw [map_mul,hg]
    _ = f a := by rw [hab,hg]
    _ = F y * f b.val := by rw [← hf a,← hab,map_mul,hf]

theorem n7_extend_chart {I K : Type} [Field K] (y : Spec (.of L) ⟶ space I K)
    (j r : I) (hj : inChart y j) (hr : inChart y r)
    (a b : I → valuationSubring p L)
    (ha : ∀ i, (a i : L) = affineCoord y j hj i)
    (hb : ∀ i, (b i : L) = affineCoord y r hr i)
    (f : R →+* valuationSubring p L) (π z t : R) (ht : f t = a r) :
    let m := algebraMap R (Localization.Away t)
    ∃ F : Localization.Away t →+* valuationSubring p L, F.comp m = f ∧
      n7_reduction_sup F (JPGeoSatIdeal (m π) (Ideal.span (Set.range (fun _ : Unit => m z)))) =
        n7_reduction_sup f (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) := by
  intro m
  obtain ⟨u,hu,_,hn,_⟩ := n7_chart_unit y j r hj hr a b ha hb
  obtain ⟨F,hF,_⟩ := n7_unit_extension f t ⟨u,hu.trans ht.symm⟩
  have he : F (m t) = (u : valuationSubring p L) :=
    (show F (m t) = f t from DFunLike.congr_fun hF t).trans (ht.trans hu.symm)
  have hnorm : ‖(F (m t) : L)‖ = 1 := by rw [he]; exact hn
  refine ⟨F,hF,?_⟩
  exact (n7_overlap_distance π z t F hnorm).trans (congrArg
    (fun g : R →+* valuationSubring p L =>
      n7_reduction_sup g (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z))))) hF)

end Q484.PackSeven
