import JABNSevenDomain
open Filter Topology
namespace Q484.AddGauss

theorem jacNSeven_ball_isometry {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧
      ∃ u : {x : V // ‖x‖ ≤ s} ≃ᵢ {x : V // ‖x‖ ≤ s},
        (∀ x, (u x).val = g x.val) ∧
        (∀ x, (u.symm x).val = e x.val) ∧
        (∀ x y, ‖x‖ ≤ s → ‖y‖ ≤ s → e (x+y) = F (e x) (e y)) := by
  obtain ⟨s,hs,hsr,_,_,u,hu,hv,hadd⟩ :=
    jabNSeven_ball_equiv F g e r hr closed hg law iso he left right
  have hi : Isometry u := by
    apply Isometry.of_dist_eq
    intro x y
    change dist (u x).val (u y).val = dist x.val y.val
    rw [hu, hu, dist_eq_norm, dist_eq_norm]
    exact iso _ _ (x.property.trans hsr.le) (y.property.trans hsr.le)
  let w : {x : V // ‖x‖ ≤ s} ≃ᵢ {x : V // ‖x‖ ≤ s} :=
    { toEquiv := u
      isometry_toFun := hi }
  exact ⟨s,hs,hsr,w,hu,hv,hadd⟩

end Q484.AddGauss
