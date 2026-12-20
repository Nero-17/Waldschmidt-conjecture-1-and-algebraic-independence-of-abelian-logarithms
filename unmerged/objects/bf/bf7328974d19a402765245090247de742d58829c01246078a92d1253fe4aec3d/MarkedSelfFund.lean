import Q484.HeightComplex.PrincipalFW
import Q484.HeightFull.DivisionDistributionDomain

namespace Q484.Height

private theorem markedSelfSpan (P : FW.Periods) (z : ℂ) :
    ∃ a b : ℝ, z = a * P.a + b * P.b := by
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
  obtain ⟨x,hx⟩ := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi z
  exact ⟨x.1,x.2,by simpa [f,Complex.real_smul] using hx.symm⟩

theorem markedSelfFund (lambdaMap : ℤ × ℤ →+ ℂ) (periods : FW.Periods)
    (period_eq : ∀ k, lambdaMap k = FW.period periods k) :
    ∃ C : Set ℂ, IsCompact C ∧ ∀ w, ∃ z ∈ C, ∃ a, w = z + lambdaMap a := by
  apply compact_period_domain
  intro z
  simpa [period_eq, FW.period] using markedSelfSpan periods z

#print axioms markedSelfFund
end Q484.Height
