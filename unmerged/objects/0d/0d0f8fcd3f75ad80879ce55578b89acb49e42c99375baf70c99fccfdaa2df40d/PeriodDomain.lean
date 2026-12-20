import Q484.HeightComplex.DyadicGeometry
namespace Q484.Height
theorem hpPeriodDomain (periods : FW.Periods) :
    ∃ D : Set ℂ, IsCompact D ∧ ∀ z : ℂ, ∃ k, z + FW.period periods k ∈ D := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • periods.a + x.2 • periods.b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective f := by
    intro x y h
    have he := periods.independent (x - y).1 (x - y).2 (by
      have hz : f (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  have hs : Function.Surjective f := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  refine ⟨f '' Set.Icc (0 : ℝ × ℝ) 1, isCompact_Icc.image
    f.continuous_of_finiteDimensional, fun z => ?_⟩
  obtain ⟨x,rfl⟩ := hs z
  refine ⟨(-⌊x.1⌋,-⌊x.2⌋), x - ((⌊x.1⌋ : ℝ),(⌊x.2⌋ : ℝ)), ?_, ?_⟩
  · exact ⟨⟨sub_nonneg.mpr (Int.floor_le _),sub_nonneg.mpr (Int.floor_le _)⟩,
      ⟨(sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le,
       (sub_lt_iff_lt_add'.mpr (Int.lt_floor_add_one _)).le⟩⟩
  · rw [map_sub]
    simp [f,FW.period,Complex.real_smul]
    ring
#print axioms hpPeriodDomain
end Q484.Height

