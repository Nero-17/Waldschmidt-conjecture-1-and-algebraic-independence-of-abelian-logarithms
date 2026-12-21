import JPackSevenBaseChart
open Q484.Main Q484.Geometry
namespace Q484.PackSeven
noncomputable section
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000

variable {p : ℕ} [Fact p.Prime] {L : Type} [NontriviallyNormedField L] [CharZero L]
    [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    {R : Type} [CommRing R]

theorem n7_ball_add (p : ℕ) [Fact p.Prime] (L : Type) [NontriviallyNormedField L]
    [CharZero L] [NormedAlgebra ℚ_[p] L] [CompleteSpace L] [IsAlgClosed L]
    (a b : L) (hab : ‖a‖ ≤ ‖b‖) : ‖a + b‖ ≤ ‖b‖ := by
  by_cases hb : b = 0
  · subst b
    simpa using hab
  have h : a / b ∈ valuationSubring p L := by
    change ‖a / b‖ ≤ 1
    rw [norm_div]
    exact (div_le_one (norm_pos_iff.mpr hb)).mpr hab
  have ht : ‖a / b + 1‖ ≤ 1 :=
    (valuationSubring p L).add_mem h (valuationSubring p L).one_mem
  rw [← div_self hb, ← add_div,norm_div] at ht
  exact (div_le_one (norm_pos_iff.mpr hb)).mp ht

def n7_ideal_distance (f : R →+* valuationSubring p L) (J : Ideal R) : ℝ :=
  sSup ((fun x => ‖(f x : L)‖) '' (J : Set R))

theorem n7_distance_max (f : R →+* valuationSubring p L) (J : Ideal R)
    {k : ℕ} (q : Fin (k+1) → R) (hq : Ideal.span (Set.range q) = J) :
    n7_ideal_distance f J =
      Finset.univ.sup' Finset.univ_nonempty (fun i => ‖(f (q i) : L)‖) := by
  subst J
  let v := fun i => ‖(f (q i) : L)‖
  let r := Finset.univ.sup' Finset.univ_nonempty v
  have hl (i) : v i ≤ r := Finset.le_sup' v (Finset.mem_univ i)
  have h0 : 0 ≤ r := (norm_nonneg _).trans (hl 0)
  apply IsGreatest.csSup_eq
  constructor
  · obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty v
    exact ⟨q i,Ideal.subset_span (Set.mem_range_self i),hi.symm⟩
  · rintro _ ⟨x,hx,rfl⟩
    change ‖(f x : L)‖ ≤ r
    change x ∈ Submodule.span R (Set.range q) at hx
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨i,rfl⟩ := hy
      exact hl i
    | zero => simpa using h0
    | add a b _ _ ha hb =>
      rw [map_add]
      change ‖(f a : L) + (f b : L)‖ ≤ r
      rcases le_total ‖(f a : L)‖ ‖(f b : L)‖ with h|h
      · exact (n7_ball_add p L _ _ h).trans hb
      · rw [add_comm]
        exact (n7_ball_add p L _ _ h).trans ha
    | smul a b _ hb =>
      rw [smul_eq_mul,map_mul]
      change ‖(f a : L) * (f b : L)‖ ≤ r
      rw [norm_mul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (f a).property).trans hb

end
end Q484.PackSeven
