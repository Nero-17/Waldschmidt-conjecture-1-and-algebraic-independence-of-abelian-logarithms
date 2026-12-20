import Mathlib
namespace Q484.JointCrystal
open Metric Filter Set
open scoped Topology

private theorem punctDisc75 (z : ℂ) (r : ℝ) :
    IsPreconnected (ball z r \ {z}) := by
  let f : ℝ × ℂ → ℂ := fun p => p.1 • p.2 + z
  have hc : Continuous f := by unfold f; fun_prop
  have eq : f '' (Ioo 0 r ×ˢ sphere (0 : ℂ) 1) = ball z r \ {z} := by
    ext w
    constructor
    · rintro ⟨⟨a,b⟩,⟨ha,hb⟩,rfl⟩
      change 0 < a ∧ a < r at ha
      have hb' : ‖b‖ = 1 := by simpa using hb
      have e : dist (f (a,b)) z = a := by
        simp [f,dist_eq_norm,norm_smul,hb',abs_of_pos ha.1]
      exact ⟨mem_ball.mpr (e.trans_lt ha.2),dist_pos.mp (e.symm ▸ ha.1)⟩
    · rintro ⟨hw,hn⟩
      have hp : 0 < ‖w-z‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      refine ⟨(‖w-z‖, ‖w-z‖⁻¹ • (w-z)), ⟨⟨hp,?_⟩,?_⟩,?_⟩
      · exact (dist_eq_norm w z).symm.trans_lt (mem_ball.mp hw)
      · simp [norm_smul,abs_of_pos hp,hp.ne']
      · change ‖w-z‖ • (‖w-z‖⁻¹ • (w-z)) + z = w
        rw [smul_inv_smul₀ hp.ne',sub_add_cancel]
  rw [← eq]
  exact (isPreconnected_Ioo.prod (isPreconnected_sphere (by simp) (0 : ℂ) 1)).image _ hc.continuousOn

theorem entry75PrimitiveExtension (f g : ℂ → ℂ) (z : ℂ)
    (hg : AnalyticAt ℂ g z) (hd : ∀ᶠ w in 𝓝[≠] z, HasDerivAt f (g w) w) :
    ∃ c : ℂ, HasDerivAt (Function.update f z c) (g z) z := by
  have near : ∀ᶠ w in 𝓝 z, DifferentiableAt ℂ g w ∧ (w ≠ z → HasDerivAt f (g w) w) :=
    (hg.eventually_analyticAt.mono fun _ h => h.differentiableAt).and
      (eventually_nhdsWithin_iff.mp hd)
  obtain ⟨r,hr,h⟩ := Metric.eventually_nhds_iff.mp near
  have dg : DifferentiableOn ℂ g (ball z r) :=
    fun w hw => (h (mem_ball.mp hw)).1.differentiableWithinAt
  obtain ⟨F,dF⟩ := dg.isExactOn_ball
  have dz (w : ℂ) (hw : w ∈ ball z r \ {z}) : HasDerivAt (f - F) 0 w := by
    simpa only [sub_self] using ((h (mem_ball.mp hw.1)).2 hw.2).sub (dF w hw.1)
  obtain ⟨a,ha⟩ := (isOpen_ball.sdiff isClosed_singleton).exists_is_const_of_deriv_eq_zero
    (punctDisc75 z r) (f := f - F)
    (fun w hw => (dz w hw).differentiableAt.differentiableWithinAt)
    (fun {w} hw => (dz w hw).deriv)
  refine ⟨F z + a,((dF z (mem_ball_self hr)).add_const a).congr_of_eventuallyEq ?_⟩
  filter_upwards [ball_mem_nhds z hr] with w hw
  by_cases e : w = z
  · subst w; simp
  · rw [Function.update_of_ne e]
    exact sub_eq_iff_eq_add'.mp (ha w ⟨hw,e⟩)

theorem entry75Meromorphic (f g : ℂ → ℂ) (z : ℂ)
    (_hf : MeromorphicAt f z) (hg : AnalyticAt ℂ g z)
    (hd : ∀ᶠ w in 𝓝[≠] z, HasDerivAt f (g w) w) :
    ∃ c : ℂ, HasDerivAt (Function.update f z c) (g z) z :=
  entry75PrimitiveExtension f g z hg hd

#print axioms entry75Meromorphic
end Q484.JointCrystal

