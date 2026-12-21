import JPackSevenGenericFiber
open Q484.Main
namespace Q484.PackSeven
set_option maxHeartbeats 1400000

theorem n7_localize_saturation {R B : Type} [CommRing R] [CommRing B]
    [Algebra R B] (U : Submonoid R) [IsLocalization U B] (π : R) (I : Ideal R) :
    Ideal.map (algebraMap R B) (JPGeoSatIdeal π I) =
      JPGeoSatIdeal (algebraMap R B π) (Ideal.map (algebraMap R B) I) := by
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    obtain ⟨n,hn⟩ := hx
    rw [Ideal.mem_comap]
    refine ⟨n,?_⟩
    rw [← map_pow,← map_mul]
    exact Ideal.mem_map_of_mem _ hn
  · intro y hy
    obtain ⟨n,hn⟩ := hy
    obtain ⟨⟨a,b⟩,hab⟩ := IsLocalization.surj U y
    change y * algebraMap R B b.val = algebraMap R B a at hab
    have hm := (Ideal.map (algebraMap R B) I).mul_mem_right (algebraMap R B b.val) hn
    rw [mul_assoc,hab,← map_pow,← map_mul,IsLocalization.mem_map_algebraMap_iff U] at hm
    obtain ⟨⟨⟨c,hc⟩,d⟩,he⟩ := hm
    change algebraMap R B (π ^ n * a) * algebraMap R B d.val = algebraMap R B c at he
    rw [← map_mul,IsLocalization.eq_iff_exists U] at he
    obtain ⟨e,he⟩ := he
    have hs : a * (d.val * e.val) ∈ JPGeoSatIdeal π I := by
      refine ⟨n,?_⟩
      rw [show π ^ n * (a * (d.val * e.val)) = e.val * (π ^ n * a * d.val) by ring,he]
      exact I.mul_mem_left _ hc
    rw [IsLocalization.mem_map_algebraMap_iff U]
    refine ⟨(⟨_,hs⟩, b * (d * e)),?_⟩
    change y * algebraMap R B (b.val * (d.val * e.val)) =
      algebraMap R B (a * (d.val * e.val))
    rw [map_mul,← mul_assoc,hab,← map_mul]

theorem n7_overlap_hyperplane {R : Type} [CommRing R] (π z t : R) :
    let f := algebraMap R (Localization.Away t)
    Ideal.map f (JPGeoSatIdeal π (Ideal.span (Set.range (fun _ : Unit => z)))) =
      JPGeoSatIdeal (f π) (Ideal.span (Set.range (fun _ : Unit => f z))) := by
  intro f
  rw [n7_localize_saturation (Submonoid.powers t),Ideal.map_span,← Set.range_comp]
  rfl

end Q484.PackSeven
