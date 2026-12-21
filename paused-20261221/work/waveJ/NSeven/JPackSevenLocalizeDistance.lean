import JPackSevenReductionSup
import JPackSevenLocalizeSat
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R B : Type} [CommRing R] [CommRing B]

theorem n7_localize_distance [Algebra R B] (U : Submonoid R) [IsLocalization U B]
    (F : B →+* valuationSubring p L) (J : Ideal R)
    (hU : ∀ d : U, ‖(F (algebraMap R B d.val) : L)‖ = 1) :
    n7_reduction_sup F (Ideal.map (algebraMap R B) J) =
      n7_reduction_sup (F.comp (algebraMap R B)) J := by
  rw [n7_reduction_normalized,n7_reduction_normalized,n7_ideal_distance,n7_ideal_distance]
  apply congrArg sSup
  apply Set.Subset.antisymm
  · rintro _ ⟨y,hy,rfl⟩
    change y ∈ Ideal.map (algebraMap R B) J at hy
    rw [IsLocalization.mem_map_algebraMap_iff U] at hy
    obtain ⟨⟨⟨a,ha⟩,d⟩,he⟩ := hy
    change y * algebraMap R B d.val = algebraMap R B a at he
    refine ⟨a,ha,?_⟩
    change ‖(F (algebraMap R B a) : L)‖ = ‖(F y : L)‖
    rw [← he,map_mul]
    change ‖(F y : L) * (F (algebraMap R B d.val) : L)‖ = ‖(F y : L)‖
    rw [norm_mul,hU d,mul_one]
  · rintro _ ⟨a,ha,rfl⟩
    exact ⟨algebraMap R B a,Ideal.mem_map_of_mem _ ha,rfl⟩

theorem n7_overlap_distance (π z t : R) (F : Localization.Away t →+* valuationSubring p L)
    (ht : ‖(F (algebraMap R (Localization.Away t) t) : L)‖ = 1) :
    let f := algebraMap R (Localization.Away t)
    n7_reduction_sup F (JPGeoSatIdeal (f π) (Ideal.span (Set.range (fun _ : Unit => f z)))) =
      n7_reduction_sup (F.comp f) (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) := by
  intro f
  have hs := n7_overlap_hyperplane π z t
  change Ideal.map f (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) =
    JPGeoSatIdeal (f π) (Ideal.span (Set.range (fun _ : Unit => f z))) at hs
  rw [← hs]
  apply n7_localize_distance (Submonoid.powers t)
  rintro ⟨d,hd⟩
  obtain ⟨n,rfl⟩ := hd
  change ‖(F (algebraMap R (Localization.Away t) (t ^ n)) : L)‖ = 1
  rw [map_pow,map_pow]
  change ‖(F (algebraMap R (Localization.Away t) t) : L) ^ n‖ = 1
  rw [norm_pow,ht,one_pow]

end Q484.PackSeven

