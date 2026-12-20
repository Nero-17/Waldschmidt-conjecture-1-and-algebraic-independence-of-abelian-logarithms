import Q484.HeightFull.VectorArchPeriods
namespace Q484.HeightFull
open Q484.Height

theorem rankMilnePeriodBasis (L : PeriodPair) :
    ∃ Λ : ℤ × ℤ →+ ℂ,
      (∀ z, z ∈ L.lattice ↔ ∃ k, Λ k = z) ∧
      (∀ z : ℂ, ∃ a b : ℝ, z = a * Λ (1,0) + b * Λ (0,1)) := by
  obtain ⟨u,v,hi⟩ := L
  refine ⟨vectorLatticeMap u v,?_,?_⟩
  · intro z
    rw [PeriodPair.mem_lattice]
    constructor
    · rintro ⟨m,n,h⟩
      exact ⟨(m,n),h⟩
    · rintro ⟨⟨m,n⟩,h⟩
      exact ⟨m,n,h⟩
  · intro z
    let f : ℝ × ℝ →ₗ[ℝ] ℂ :=
      (LinearMap.fst ℝ ℝ ℝ).smulRight u + (LinearMap.snd ℝ ℝ ℝ).smulRight v
    have hinj : Function.Injective f := by
      apply (injective_iff_map_eq_zero _).mpr
      rintro ⟨a,b⟩ h
      obtain ⟨ha,hb⟩ := (vectorArchPeriods u v hi).independent a b
        (by simpa [f,Complex.real_smul,vectorArchPeriods] using h)
      exact Prod.ext ha hb
    have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
      simp [Module.finrank_prod,Complex.finrank_real_complex]
    obtain ⟨⟨a,b⟩,h⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hinj z
    refine ⟨a,b,?_⟩
    change z = a * (((1 : ℤ) : ℂ)*u + ((0 : ℤ) : ℂ)*v) +
      b * (((0 : ℤ) : ℂ)*u + ((1 : ℤ) : ℂ)*v)
    simpa [f,Complex.real_smul] using h.symm

#print axioms rankMilnePeriodBasis
end Q484.HeightFull
