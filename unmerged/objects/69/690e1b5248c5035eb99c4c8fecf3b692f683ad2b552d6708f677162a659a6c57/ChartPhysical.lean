import Q484.HeightComplex.ChartMarkedBound
namespace Q484.Height.MarkedProjection
open Q484.Scales Filter
variable {I : Type} [Fintype I] {K : I → Type} [∀ i, Fintype (K i)] {d : ℕ}
set_option maxHeartbeats 3000000

theorem FrameForms.physical (A : FrameForms K d) (E : EllipticChart K)
    (P : FW.Periods) (S : I → Finset ℂ)
    (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    (origin : ∀ i, 0 ∈ S i)
    (signs : ∀ i j, E.q i j ∈ S i ∧ -E.q i j ∈ S i)
    (add : ∀ i j z, E.S z ≠ 0 → (E.X z - E.X (E.q i j)) * (E.S z * E.S (E.q i j))^2 =
      -(E.S (z + E.q i j) * E.S (z - E.q i j)))
    {v : ℕ} (hv : 154 ≤ v) :
    ∀ᶠ m : ℕ in atTop, ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
      (∀ i, FW.away P (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
      A.safe E x ∧ (∀ j, ‖A.chart E x j‖ ≤ smoothR m^154) ∧
        ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - E.ζ (A.z i x)‖ ≤ smoothR m^v := by
  have sep (i : I) (q : ℂ) (hq : -q ∈ S i) :=
    chartSeparated E.S E.hd simple P (S i) (A.z i) (A.z i).continuous_of_finiteDimensional q
      (fun a ha => by
        obtain ⟨k,hk⟩ := zeros a ha
        exact ⟨-q,hq,k,by rw [hk]; ring⟩)
  filter_upwards [eventually_all.mpr (fun i => sep i 0 (by simpa using origin i)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep i (E.q i j) (signs i j).2)),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => sep i (-E.q i j)
      (by simpa using (signs i j).1))),
    eventually_all.mpr (fun i => A.ellipticBound E i),
    eventually_all.mpr (fun i => eventually_all.mpr (fun j => A.markBound E i j (add i j))),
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
  · simpa only [FrameForms.chart,affine,norm_one] using one_le_pow₀ hr (n:=154)
  · exact hu
  · fin_cases r
    · exact (he i).1
    · exact (he i).2.1
    · exact (he i).2.2
  · fin_cases r
    · exact (hm i j).2.1
    · exact (hm i j).2.2.1
    · exact (hm i j).2.2.2
end Q484.Height.MarkedProjection
