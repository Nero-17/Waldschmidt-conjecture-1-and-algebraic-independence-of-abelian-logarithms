import Q484.HeightComplex.BadDual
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




theorem markedArchTorSpan (Λ quasi : ℤ × ℤ →+ ℂ) (ω₁ ω₂ : ℂ)
    (period_eq : ∀ k, Λ k = k.1 * ω₁ + k.2 * ω₂)
    (span : ∀ z : ℂ, ∃ a b : ℝ, z = a * ω₁ + b * ω₂) :
    ∃ g : ℂ →ₗ[ℝ] ℂ, ∀ v, g (Λ v) = quasi v := by
  obtain ⟨u,v,_,hu,hu',hv,hv',_⟩ := period_dual_of_span ω₁ ω₂ span
  have hi : ∀ x y : ℝ, x * ω₁ + y * ω₂ = 0 → x = 0 ∧ y = 0 := by
    intro x y e
    have he : x • ω₁ + y • ω₂ = 0 := by simpa [Complex.real_smul] using e
    exact ⟨by simpa only [map_add,map_smul,hu,hu',smul_eq_mul,mul_one,mul_zero,add_zero,map_zero] using congrArg u he,by simpa only [map_add,map_smul,hv,hv',smul_eq_mul,mul_one,mul_zero,zero_add,map_zero] using congrArg v he⟩
  exact markedArchTorPeriod ⟨ω₁,ω₂,hi⟩ Λ quasi period_eq

#print axioms markedArchTorSpan
end Q484.Height.SigmaExtension

