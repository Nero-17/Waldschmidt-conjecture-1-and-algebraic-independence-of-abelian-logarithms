import Q484.HeightComplex.PeriodDomain
namespace Q484.Height

theorem markedArchPeriods {T : Type*} [AddCommGroup T]
    (P : FW.Periods) (Λ : ℤ × ℤ →+ ℂ) (eq : ∀ k, Λ k = FW.period P k)
    (π : ℂ →+ T) (onto : Function.Surjective π)
    (exactness : ∀ z, π z = 0 ↔ ∃ k, Λ k = z) :
    Function.Injective Λ ∧ (∀ z : ℂ, ∃ a b : ℝ, z = a * P.a + b * P.b) ∧
      ∃ M : Set ℂ, IsCompact M ∧ ∀ t, ∃ z ∈ M, π z = t := by
  let f : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • P.a + x.2 • P.b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective f := by
    intro x y h
    have he := P.independent (x - y).1 (x - y).2 (by
      have hz : f (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  refine ⟨?_,?_,?_⟩
  · have h (k : ℤ × ℤ) : Λ k = f ((k.1:ℝ),(k.2:ℝ)) := by
      rw [eq]
      simp [FW.period,f,Complex.real_smul]
    intro x y he
    rw [h,h] at he
    obtain ⟨h₁,h₂⟩ : x.1 = y.1 ∧ x.2 = y.2 := by simpa using hi he
    exact Prod.ext h₁ h₂
  · have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
      simp [Module.finrank_prod, Complex.finrank_real_complex]
    intro z
    obtain ⟨x,rfl⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi z
    exact ⟨x.1,x.2,by simp [f,Complex.real_smul]⟩
  · obtain ⟨M,hM,rep⟩ := hpPeriodDomain P
    refine ⟨M,hM,fun t => ?_⟩
    obtain ⟨z,rfl⟩ := onto t
    obtain ⟨k,hk⟩ := rep z
    exact ⟨_,hk,by rw [map_add,(exactness _).mpr ⟨k,eq k⟩,add_zero]⟩

#print axioms markedArchPeriods
end Q484.Height
