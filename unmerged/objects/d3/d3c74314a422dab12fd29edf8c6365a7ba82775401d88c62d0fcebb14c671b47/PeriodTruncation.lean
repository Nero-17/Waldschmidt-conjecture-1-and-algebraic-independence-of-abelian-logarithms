import Q484.HeightComplex.DyadicGeometry

namespace Q484.Height
open scoped Classical
set_option maxHeartbeats 1200000

theorem hpPeriodBox (periods : FW.Periods) (R : ℝ) :
    ∃ T : Finset (ℤ × ℤ), ∀ t, ‖FW.period periods t‖ ≤ R → t ∈ T := by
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
  let e := LinearEquiv.ofBijective f
    ⟨hi,(LinearMap.injective_iff_surjective_of_finrank_eq_finrank hd).mp hi⟩
  let g := e.symm.toContinuousLinearEquiv.toContinuousLinearMap
  let n : ℤ := ⌈‖g‖ * R⌉
  refine ⟨(Finset.Icc (-n) n) ×ˢ (Finset.Icc (-n) n),fun t ht => ?_⟩
  have he : g (FW.period periods t) = ((t.1 : ℝ),(t.2 : ℝ)) := by
    change e.symm (FW.period periods t) = _
    apply e.symm_apply_eq.mpr
    change FW.period periods t = f _
    simp [FW.period, f, Complex.real_smul]
  have hb : ‖((t.1 : ℝ),(t.2 : ℝ))‖ ≤ (n : ℝ) := by
    rw [← he]
    exact (g.le_opNorm _).trans ((mul_le_mul_of_nonneg_left ht
      (norm_nonneg _)).trans (Int.le_ceil _))
  rw [Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff] at hb
  change |(t.1 : ℝ)| ≤ (n : ℝ) ∧ |(t.2 : ℝ)| ≤ (n : ℝ) at hb
  have h₁ : |t.1| ≤ n := by exact_mod_cast hb.1
  have h₂ : |t.2| ≤ n := by exact_mod_cast hb.2
  exact Finset.mem_product.mpr ⟨Finset.mem_Icc.mpr (abs_le.mp h₁),
    Finset.mem_Icc.mpr (abs_le.mp h₂)⟩

theorem hpPeriodTruncation {d : ℕ} {I : Type} [Fintype I] {J₀ : I → Type}
    (A : MarkedProjection.FrameForms J₀ d) (periods : FW.Periods) (S : I → Finset ℂ) :
    ∃ T : Finset (ℤ × ℤ), ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 → ∀ i, ∀ u ∈ S i,
      ∀ t ∉ T, 4 ≤ ‖A.z i x - u - FW.period periods t‖ := by
  let Z := fun i => (A.z i).toContinuousLinearMap
  let B := fun i => ‖Z i‖ * 2 + ∑ u ∈ S i, ‖u‖
  obtain ⟨T,hT⟩ := hpPeriodBox periods ((∑ i, B i) + 4)
  refine ⟨T,fun x hx i u hu t ht => ?_⟩
  have hz : ‖A.z i x‖ ≤ ‖Z i‖ * 2 :=
    ((Z i).le_opNorm _).trans (mul_le_mul_of_nonneg_left hx (norm_nonneg _))
  have hu' : ‖u‖ ≤ ∑ v ∈ S i, ‖v‖ :=
    Finset.single_le_sum (f := fun v => ‖v‖) (fun _ _ => norm_nonneg _) hu
  have hB : B i ≤ ∑ j, B j :=
    Finset.single_le_sum (f := B) (fun _ _ => by unfold B; positivity) (Finset.mem_univ i)
  have hs := ((norm_sub_le (A.z i x) u).trans (add_le_add hz hu')).trans hB
  by_contra! h
  apply ht
  apply hT
  calc
    _ = ‖(A.z i x - u) - (A.z i x - u - FW.period periods t)‖ := by rw [sub_sub_cancel]
    _ ≤ _ := (norm_sub_le _ _).trans (add_le_add hs h.le)

#print axioms hpPeriodTruncation
end Q484.Height

