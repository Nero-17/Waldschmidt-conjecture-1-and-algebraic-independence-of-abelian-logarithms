import JAANSevenOutputs
open Filter Topology
namespace Q484.AddGauss

theorem jabNSeven_ball_equiv {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      Set.BijOn g {x | ‖x‖ ≤ s} {x | ‖x‖ ≤ s} ∧
      Set.BijOn e {x | ‖x‖ ≤ s} {x | ‖x‖ ≤ s} ∧
      ∃ u : {x : V // ‖x‖ ≤ s} ≃ {x : V // ‖x‖ ≤ s},
        (∀ x, (u x).val = g x.val) ∧
        (∀ x, (u.symm x).val = e x.val) ∧
        (∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y)) := by
  obtain ⟨he0,a,ha,har,heq⟩ :=
    jaaNSeven_inverse_ball F g e r hr closed hg law iso he left right
  obtain ⟨b,hb,hsub⟩ := Metric.mem_nhds_iff.mp (left.and right)
  let s := min a (b / 2)
  have hs : 0 < s := lt_min ha (half_pos hb)
  have hsa : s ≤ a := min_le_left _ _
  have hsr := hsa.trans_lt har
  have hz : ‖(0 : V)‖ ≤ s := by simpa using hs.le
  have inv (x : V) (hx : ‖x‖ ≤ s) : e (g x) = x ∧ g (e x) = x := by
    apply hsub
    rw [Metric.mem_ball,dist_zero_right]
    exact (hx.trans (min_le_right _ _)).trans_lt (half_lt_self hb)
  have mg (x : V) (hx : ‖x‖ ≤ s) : ‖g x‖ ≤ s := by
    have h : ‖g x‖ = ‖x‖ := by
      simpa [hg] using iso x 0 (hx.trans hsr.le) (hz.trans hsr.le)
    exact h.le.trans hx
  have me (x : V) (hx : ‖x‖ ≤ s) : ‖e x‖ ≤ s := by
    have h : ‖e x‖ = ‖x‖ := by
      simpa [he0] using (heq x 0 (hx.trans hsa) (hz.trans hsa)).2
    exact h.le.trans hx
  let u : {x : V // ‖x‖ ≤ s} ≃ {x : V // ‖x‖ ≤ s} :=
    { toFun := fun x => ⟨g x.val,mg _ x.property⟩
      invFun := fun x => ⟨e x.val,me _ x.property⟩
      left_inv := fun x => Subtype.ext (inv _ x.property).1
      right_inv := fun x => Subtype.ext (inv _ x.property).2 }
  refine ⟨s,hs,hsr,⟨fun x hx => mg x hx,?_,?_⟩,
    ⟨fun x hx => me x hx,?_,?_⟩,u,fun _ => rfl,fun _ => rfl,
    fun x y hx hy => (heq x y (hx.trans hsa) (hy.trans hsa)).1⟩
  · intro x hx y hy h
    exact (inv x hx).1.symm.trans ((congrArg e h).trans (inv y hy).1)
  · intro x hx
    exact ⟨e x,me x hx,(inv x hx).2⟩
  · intro x hx y hy h
    exact (inv x hx).2.symm.trans ((congrArg g h).trans (inv y hy).2)
  · intro x hx
    exact ⟨g x,mg x hx,(inv x hx).1⟩

end Q484.AddGauss
