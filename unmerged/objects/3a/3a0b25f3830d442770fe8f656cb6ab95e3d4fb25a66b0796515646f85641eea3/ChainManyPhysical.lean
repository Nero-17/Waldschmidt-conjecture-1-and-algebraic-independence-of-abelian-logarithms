import Q484.HeightComplex.PoleMarks
import Q484.JointCrystal.ManyBoxChartBalls
import Q484.HeightComplex.ChartMarkedBound
namespace Q484.Height.MarkedProjection
open Q484.Scales Filter
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {d : ℕ}
set_option maxHeartbeats 3000000

theorem FrameForms.manyPhysical (A : FrameForms K d) (E : I → EllipticChart K)
    (P : I → FW.Periods) (S : I → Finset ℂ)
    (simple : ∀ i z, (E i).S z = 0 → deriv (E i).S z ≠ 0)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (P i) k)
    (origin : ∀ i, 0 ∈ S i)
    (signs : ∀ i j, (E i).q i j ∈ S i ∧ -(E i).q i j ∈ S i)
    (add : ∀ i j z, (E i).S z ≠ 0 → ((E i).X z - (E i).X ((E i).q i j)) * ((E i).S z * (E i).S ((E i).q i j))^2 =
      -((E i).S (z + (E i).q i j) * (E i).S (z - (E i).q i j)))
    {v : ℕ} (hv : 154 ≤ v) :
    ∀ᶠ m : ℕ in atTop, ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
      (∀ i, FW.away (P i) (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
      A.manySafe E x ∧ (∀ j, ‖A.manyChart E x j‖ ≤ smoothR m^154) ∧
        ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - (E i).ζ (A.z i x)‖ ≤ smoothR m^v := by
  have sep (i : I) (q : ℂ) (hq : -q ∈ S i) :=
    chartSeparated (E i).S (E i).hd (simple i) (P i) (S i) (A.z i) (A.z i).continuous_of_finiteDimensional q
      (fun a ha => by
        obtain ⟨k,hk⟩ := zeros i a ha
        exact ⟨-q,hq,k,by rw [hk]; ring⟩)
  filter_upwards [eventually_all.mpr (fun i => sep i 0 (by simpa using origin i)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep i ((E i).q i j) (signs i j).2)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep i (-(E i).q i j)
      (by simpa using (signs i j).1))),
    eventually_all.mpr (fun i => A.ellipticBound (E i) i),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => A.markBound (E i) i j (add i j))),
    chartCompact _ A.x.continuous_of_finiteDimensional,
    smooth_top.eventually (eventually_ge_atTop 1)] with m h₀ h₁ h₂ hE hM hX hr
  intro x hx ha
  simp only [add_zero] at h₀
  have he (i) := hE i x hx (h₀ i x hx (ha i)).1 (h₀ i x hx (ha i)).2
  have hm (i) (j : K i) := hM i j x hx (by
    intro a h
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rcases h with rfl | rfl | rfl
    · exact h₀ i x hx (ha i)
    · exact h₁ i j x hx (ha i)
    · exact h₂ i j x hx (ha i))
  have hv' := pow_le_pow_right₀ hr hv
  have hu : ‖A.x x‖ ≤ smoothR m^154 := (hX x hx).trans (by
    simpa only [pow_one] using pow_le_pow_right₀ hr (by decide : 1 ≤ 154))
  refine ⟨⟨fun i => (h₀ i x hx (ha i)).1,fun i j => (h₁ i j x hx (ha i)).1,
    fun i j => (hm i j).1⟩,?_,hu.trans hv',fun i => (he i).1.trans hv'⟩
  rintro ⟨_,_|(_|⟨i,r⟩|⟨⟨i,j⟩,r⟩)⟩
  · simpa only [FrameForms.manyChart,affine,norm_one] using one_le_pow₀ hr (n:=154)
  · exact hu
  · fin_cases r
    · exact (he i).1
    · exact (he i).2.1
    · exact (he i).2.2
  · fin_cases r
    · exact (hm i j).2.1
    · exact (hm i j).2.2.1
    · exact (hm i j).2.2.2
#print axioms FrameForms.manyPhysical
end Q484.Height.MarkedProjection

namespace Q484.Height
open MarkedProjection
open scoped Classical
variable {I : Type} {J : I → Type} [∀ i, Fintype (J i)] (E : EllipticChart J)
theorem hpPoleDistinctAt {G : Type*} [AddCommGroup G] (P : FW.Periods)
    (π : ℂ →+ G) (period : ∀ k, π (FW.period P k) = 0)
    (i : I) (free : LinearIndependent ℤ (fun j => π (E.q i j))) :
    ∀ u ∈ hpPoleMarks E i, ∀ v ∈ hpPoleMarks E i, ∀ k,
      u-v = FW.period P k → u = v := by
  intro u hu v hv k h
  have rep (z : ℂ) (hz : z ∈ hpPoleMarks E i) :
      ∃ c : J i → ℤ, ∑ j, c j • E.q i j = z := by
    by_cases hn : z = 0
    · exact ⟨fun _ => 0,by simp [hn]⟩
    obtain ⟨j,hj|hj⟩ := hpPoleCover E i z hz hn
    · exact ⟨fun l => if l = j then 1 else 0,by simp [ite_smul,hj]⟩
    · exact ⟨fun l => if l = j then -1 else 0,by simp [ite_smul,hj]⟩
  obtain ⟨a,ha⟩ := rep u hu
  obtain ⟨b,hb⟩ := rep v hv
  have he : ∑ j, (a j-b j) • π (E.q i j) = 0 := by
    have hh := congrArg π h
    rw [period,← ha,← hb,map_sub,map_sum,map_sum] at hh
    simpa only [sub_smul,Finset.sum_sub_distrib,map_zsmul] using hh
  have hab : a = b := funext fun j => sub_eq_zero.mp
    (linearIndependent_iff'.mp free Finset.univ (fun l => a l-b l) he j (Finset.mem_univ _))
  rw [← ha,← hb,hab]

#print axioms hpPoleDistinctAt
end Q484.Height

