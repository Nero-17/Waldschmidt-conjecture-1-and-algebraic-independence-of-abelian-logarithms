import Q484.HeightComplex.PeriodDomain
namespace Q484.HeightFull
open Q484.Height
set_option maxHeartbeats 1200000

theorem markedArchVecPeriod {G H : Type*} [AddCommGroup G] [AddCommGroup H]
    (expV : ℂ × ℂ →+ G) (u : ℂ →+ H)
    (P : FW.Periods) (lam eta : ℤ × ℤ →+ ℂ)
    (eq : ∀ k, lam k = FW.period P k)
    (exactness : ∀ z, u z = 0 ↔ ∃ k, lam k = z)
    (vertical : ∀ a, expV (0,a) = 0 → a = 0)
    (periodV : ∀ k, expV (lam k,eta k) = 0)
    (proj : ∀ a b, expV (a,b) = 0 → u a = 0) :
    ∃ L : ℂ →L[ℝ] ℂ, ∀ a b, expV (a,b) = 0 → b = L a := by
  let f (a b : ℂ) : (ℝ × ℝ) →ₗ[ℝ] ℂ :=
    { toFun := fun x => x.1 • a + x.2 • b
      map_add' := by intro x y; simp only [Prod.fst_add, Prod.snd_add, add_smul]; abel
      map_smul' := by intro r x; simp [smul_add, mul_smul] }
  have hi : Function.Injective (f P.a P.b) := by
    intro x y h
    have he := P.independent (x - y).1 (x - y).2 (by
      have hz : f P.a P.b (x - y) = 0 := by rw [map_sub,h,sub_self]
      simpa [f,Complex.real_smul] using hz)
    exact sub_eq_zero.mp (Prod.ext he.1 he.2)
  have hd : Module.finrank ℝ (ℝ × ℝ) = Module.finrank ℝ ℂ := by
    simp [Module.finrank_prod, Complex.finrank_real_complex]
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi
  let e := LinearEquiv.ofBijective (f P.a P.b) ⟨hi,hs⟩
  let g := f (eta (1,0)) (eta (0,1))
  refine ⟨(g.comp e.symm.toLinearMap).toContinuousLinearMap, ?_⟩
  intro a b h
  obtain ⟨k,rfl⟩ := (exactness a).mp (proj a b h)
  have hv : expV (0,b - eta k) = 0 := by
    simpa only [Prod.mk_sub_mk,sub_self] using
      (show expV ((lam k,b) - (lam k,eta k)) = 0 by rw [map_sub,h,periodV,sub_self])
  have he : lam k = e ((k.1:ℝ),(k.2:ℝ)) := by
    rw [eq]
    change FW.period P k = f P.a P.b _
    simp [FW.period,f,Complex.real_smul]
  change b = g (e.symm (lam k))
  rw [sub_eq_zero.mp (vertical _ hv),he,e.symm_apply_apply]
  have hk : k.1 • ((1,0) : ℤ × ℤ) + k.2 • ((0,1) : ℤ × ℤ) = k := by
    ext <;> simp
  exact (congrArg eta hk).symm.trans (by
    rw [map_add,map_zsmul,map_zsmul]
    simp [g,f,Complex.real_smul,zsmul_eq_mul])

#print axioms markedArchVecPeriod
end Q484.HeightFull
