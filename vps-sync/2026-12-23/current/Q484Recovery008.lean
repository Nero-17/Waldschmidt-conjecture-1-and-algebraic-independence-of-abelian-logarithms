import Q484Recovery004
import Q484Recovery006
import JPackSevenSaturationPower
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000

theorem n7_recovery008_uniform_power {R : Type} [CommRing R] [IsNoetherianRing R]
    (π : R) (I : Ideal R) :
    ∃ N : ℕ, (∀ x ∈ JPGeoSatIdeal π I, π ^ N * x ∈ I) ∧
      ∀ J : Ideal R, Ideal.map (algebraMap R (Localization.Away π)) J =
        Ideal.map (algebraMap R (Localization.Away π)) I →
      ∀ x ∈ J, π ^ N * x ∈ I := by
  obtain ⟨N,hN⟩ := n7_saturation_power π I
  refine ⟨N,hN,?_⟩
  intro J hgen x hx
  apply hN
  rw [← (n7_recovery006_same_generic_fiber π I J).mp hgen]
  exact ⟨0,by simpa using hx⟩

theorem n7_recovery008_hyperplane
    {R : Type} [CommRing R] [IsNoetherianRing R] (π z : R)
    {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L] :
    let I := Ideal.span (Set.range (fun _ : Unit => z))
    let J := JPGeoSatIdeal π I
    ∃ N : ℕ, (∀ x ∈ J, ∃ b : R, π ^ N * x = z * b) ∧
      ∀ k m : ℕ, ∀ q : Fin (k+1) → R, ∀ s : Fin (m+1) → R,
        Ideal.span (Set.range q) = J → Ideal.span (Set.range s) = J →
        ∀ F : ℕ → R →+* valuationSubring p L,
        (fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(F n (q i) : L)‖)) =
        (fun n => Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(F n (s i) : L)‖)) := by
  intro I J
  obtain ⟨N,hN,_⟩ := n7_recovery008_uniform_power π I
  refine ⟨N,?_,fun _ _ q s hq hs F => n7_recovery004_generator_limit q s (hq.trans hs.symm) F⟩
  intro x hx
  have h := hN x hx
  unfold I at h
  rw [Set.range_const,Ideal.mem_span_singleton] at h
  exact h

end Q484.PackSeven
