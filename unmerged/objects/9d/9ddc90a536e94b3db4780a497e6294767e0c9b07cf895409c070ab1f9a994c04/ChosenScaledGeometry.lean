import Q484.HeightComplex.BadAxes
import Q484.HeightComplex.BadDual
import Q484.HeightComplex.BadDyadic
import Q484.HeightComplex.PeriodTruncation
import Q484.HeightComplex.ChartPhysicalBound

namespace Q484.Height
open Filter Q484.Scales MarkedProjection
open scoped Classical

private theorem chosen_period_span (P : FW.Periods) (z : ℂ) :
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

private theorem chosen_scaled_dual {a b : ℂ} {B c : ℝ}
    (u : ℂ →L[ℝ] ℝ) (hu : u a = 1) (hv : u b = 0) (hb : ‖u‖ ≤ B)
    (hc : 1 ≤ |c|) :
    ∃ u' : ℂ →L[ℝ] ℝ, u' (c • a) = 1 ∧ u' (c • b) = 0 ∧ ‖u'‖ ≤ B := by
  have hn : c ≠ 0 := by intro h; rw [h,abs_zero] at hc; exact one_pos.not_ge hc
  refine ⟨c⁻¹ • u, by rw [ContinuousLinearMap.smul_apply,map_smul,hu,smul_eq_mul,smul_eq_mul,mul_one,inv_mul_cancel₀ hn], by rw [ContinuousLinearMap.smul_apply,map_smul,hv,smul_zero,smul_zero], ?_⟩
  rw [norm_smul,Real.norm_eq_abs,abs_inv]
  exact (mul_le_of_le_one_left (norm_nonneg _) (inv_le_one_of_one_le₀ hc)).trans hb

set_option maxHeartbeats 2200000
theorem chosen_geometry_eventually {d : ℕ} {I : Type} [Fintype I]
    {K : I → Type} [∀ i, Fintype (K i)]
    (A : FrameForms K d) (E : EllipticChart K)
    (P : FW.Periods) (S : I → Finset ℂ)
    (axes : ∀ i, ∃ a b : Fin d, a ≠ b ∧
      ∃ c : ℝ, 1 ≤ |c| ∧ A.z i (Pi.single a 1) = c • P.a ∧
        A.z i (Pi.single b 1) = c • P.b)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, A.z i (hpComplexCenter x) - u ≠ FW.period P t) → ok x) →
      (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
        (∀ i, FW.away P (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
        A.safe E x ∧ (∀ j, ‖A.chart E x j‖ ≤ smoothR m^154) ∧
          ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - E.ζ (A.z i x)‖ ≤ smoothR m^v) →
      DyadicGeometry (m := m) (k := k) A E P S ok p v ((smoothR m^v)⁻¹) := by
  obtain ⟨T,outside⟩ := hpPeriodTruncation A P S
  obtain ⟨u,w,B,hu,hu',hw,hw',hb,cu,cw⟩ := period_dual_of_span P.a P.b (chosen_period_span P)
  let Z := fun i => (A.z i).toContinuousLinearMap
  filter_upwards [eventually_ge_atTop 1, chartWeight hp hv,
    chartWeight (p := 1) (v := 154) le_rfl le_rfl,
    hp_deleted_eventually d (Fintype.card (HpLift S T)) 1 B 1 one_pos,
    smooth_top.eventually (eventually_ge_atTop (∑ i, ‖Z i‖))] with m hm wt wt' budget hZ
  intro k hk inst ok hok phys
  have hr := budget.1
  have he : 0 < (smoothR m^50)⁻¹ := inv_pos.mpr (pow_pos (smoothR_pos m) _)
  refine hp_dyadic_geometry A E P S T ok p v hd (by omega) hb.le wt.1 wt.2.1
    hr ?_ budget.2.1 ?_ outside ?_ ?_ phys
  · apply (inv_le_inv₀ (by positivity) (pow_pos (smoothR_pos m) _)).mpr
    rw [Nat.cast_pow]
    exact (pow_le_pow_right₀ hr (by decide : 50 ≤ 154)).trans
      (wt'.2.1.trans (pow_le_pow_right₀ (by exact_mod_cast hm : (1:ℝ) ≤ m) hk))
  · intro i x
    have h : ‖Z i‖ ≤ ∑ j, ‖Z j‖ :=
      Finset.single_le_sum (f := fun j => ‖Z j‖) (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    exact ((Z i).le_opNorm x).trans (mul_le_mul_of_nonneg_right (h.trans hZ) (norm_nonneg _))
  · intro i a _ t _
    obtain ⟨j,l,hl,c,hc,hj,hl'⟩ := axes i
    obtain ⟨u',h₁,h₂,c₁⟩ := chosen_scaled_dual u hu hu' cu hc
    obtain ⟨w',h₃,h₄,c₂⟩ := chosen_scaled_dual w hw' hw cw hc
    exact hp_axis_disc (A.z i) j l hl _ _ (a + FW.period P t) hj hl'
      u' w' h₁ h₂ h₄ h₃ hb.le he.le c₁ c₂
  · intro x hx
    apply hok x
    intro i a ha t h
    have hpos := hx i a ha t
    rw [h, sub_self,norm_zero] at hpos
    linarith
#print axioms chosen_geometry_eventually
end Q484.Height


