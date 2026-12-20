import Q484.HeightComplex.PrincipalFW
namespace Q484.Height.SigmaExtension

theorem markedArchTorPeriod (P : FW.Periods) (Λ quasi : ℤ × ℤ →+ ℂ)
    (h : ∀ k, Λ k = FW.period P k) :
    ∃ g : ℂ →ₗ[ℝ] ℂ, ∀ v, g (Λ v) = quasi v := by
  let lin (a b : ℂ) : ℝ × ℝ →ₗ[ℝ] ℂ :=
    (LinearMap.fst ℝ ℝ ℝ).smulRight a + (LinearMap.snd ℝ ℝ ℝ).smulRight b
  have hinj : Function.Injective (lin P.a P.b) := by
    apply (injective_iff_map_eq_zero _).mpr
    rintro ⟨x,y⟩ e
    obtain ⟨hx,hy⟩ := P.independent x y (by simpa [lin,Complex.real_smul] using e)
    exact Prod.ext hx hy
  obtain ⟨l,hl⟩ := LinearMap.exists_leftInverse_of_injective _ (LinearMap.ker_eq_bot.mpr hinj)
  refine ⟨(lin (quasi (1,0)) (quasi (0,1))).comp l,?_⟩
  rintro ⟨m,n⟩
  have eq : Λ (m,n) = lin P.a P.b (m,n) := by
    simp [h,FW.period,lin,Complex.real_smul]
  rw [eq,LinearMap.comp_apply,← LinearMap.comp_apply l,hl,LinearMap.id_apply]
  have e : (m,n) = m • ((1,0) : ℤ × ℤ) + n • ((0,1) : ℤ × ℤ) := by
    ext <;> simp
  conv_rhs => rw [e,map_add,map_zsmul,map_zsmul]
  simp [lin,Complex.real_smul,zsmul_eq_mul]

#print axioms markedArchTorPeriod
end Q484.Height.SigmaExtension



