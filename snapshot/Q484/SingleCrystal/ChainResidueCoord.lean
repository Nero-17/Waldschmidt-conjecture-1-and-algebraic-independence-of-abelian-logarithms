import Q484.HeightComplex.PrincipalFW

noncomputable section
namespace Q484.Height.FW

def residueCoord (P : Periods) : ℂ ≃L[ℝ] ℝ × ℝ := by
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
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  exact (LinearEquiv.ofBijective f ⟨hi,
    (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩).toContinuousLinearEquiv.symm

theorem residueCoord_symm (P : Periods) (x : ℝ × ℝ) :
    (residueCoord P).symm x = x.1 * P.a + x.2 * P.b := by
  change x.1 • P.a + x.2 • P.b = _
  simp only [Complex.real_smul]

@[simp] theorem residueCoord_period (P : Periods) (k : ℤ × ℤ) :
    residueCoord P (period P k) = ((k.1 : ℝ), (k.2 : ℝ)) := by
  apply (residueCoord P).symm.injective
  rw [ContinuousLinearEquiv.symm_apply_apply, residueCoord_symm]
  simp [period]

@[simp] theorem residueCoord_add_period (P : Periods) (z : ℂ) (k : ℤ × ℤ) :
    residueCoord P (z + period P k) = residueCoord P z + ((k.1 : ℝ), (k.2 : ℝ)) := by
  rw [map_add, residueCoord_period]

#print axioms residueCoord_period
#print axioms residueCoord_add_period
end Q484.Height.FW
