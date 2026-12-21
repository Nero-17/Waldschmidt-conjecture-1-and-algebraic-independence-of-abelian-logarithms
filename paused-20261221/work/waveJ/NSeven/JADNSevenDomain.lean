import JACNSevenDomain
open Filter Topology
namespace Q484.AddGauss

theorem jadNSeven_subball {V : Type*} [NormedAddCommGroup V] [IsUltrametricDist V]
    (F : V → V → V) (g e : V → V) (r : ℝ) (hr : 0 < r)
    (closed : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖F x y‖ ≤ r)
    (hg : g 0 = 0) (law : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → g (F x y) = g x + g y)
    (iso : ∀ x y, ‖x‖ ≤ r → ‖y‖ ≤ r → ‖g x - g y‖ = ‖x - y‖)
    (he : ContinuousAt e 0) (left : ∀ᶠ x in 𝓝 (0 : V), e (g x) = x)
    (right : ∀ᶠ x in 𝓝 (0 : V), g (e x) = x) (δ : ℝ) (hδ : 0 < δ) :
    ∃ s : ℝ, 0 < s ∧ s < r ∧ s < δ ∧
      ∀ t : ℝ, t ≤ s →
        Set.BijOn g {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
        Set.BijOn e {x | ‖x‖ ≤ t} {x | ‖x‖ ≤ t} ∧
        (∀ x, ‖x‖ ≤ s → (‖g x‖ ≤ t ↔ ‖x‖ ≤ t) ∧ (‖e x‖ ≤ t ↔ ‖x‖ ≤ t)) ∧
        (∀ x y, ‖x‖ ≤ t → ‖y‖ ≤ t → e (x+y) = F (e x) (e y)) := by
  obtain ⟨a,ha,har,u,hu,hv,hadd⟩ :=
    jacNSeven_ball_isometry F g e r hr closed hg law iso he left right
  have gn (x : V) (hx : ‖x‖ ≤ a) : ‖g x‖ = ‖x‖ := by
    have hz : ‖(0 : V)‖ ≤ r := by simpa using hr.le
    simpa [hg] using iso x 0 (hx.trans har.le) hz
  have eg (x : V) (hx : ‖x‖ ≤ a) : e (g x) = x := by
    let z : {x : V // ‖x‖ ≤ a} := ⟨x,hx⟩
    exact (congrArg e (hu z).symm).trans ((hv (u z)).symm.trans
      (congrArg Subtype.val (u.symm_apply_apply z)))
  have ge (x : V) (hx : ‖x‖ ≤ a) : g (e x) = x := by
    let z : {x : V // ‖x‖ ≤ a} := ⟨x,hx⟩
    exact (congrArg g (hv z).symm).trans ((hu (u.symm z)).symm.trans
      (congrArg Subtype.val (u.apply_symm_apply z)))
  have en (x : V) (hx : ‖x‖ ≤ a) : ‖e x‖ = ‖x‖ := by
    have hm : ‖e x‖ ≤ a := by
      change ‖e (⟨x,hx⟩ : {x : V // ‖x‖ ≤ a}).val‖ ≤ a
      rw [← hv]
      exact (u.symm ⟨x,hx⟩).property
    exact (gn _ hm).symm.trans (congrArg norm (ge x hx))
  refine ⟨min a (δ / 2),lt_min ha (half_pos hδ),(min_le_left _ _).trans_lt har,
    (min_le_right _ _).trans_lt (half_lt_self hδ),?_⟩
  intro t ht
  have hta := ht.trans (min_le_left _ _)
  have mg (x : V) (hx : ‖x‖ ≤ t) := (gn x (hx.trans hta)).le.trans hx
  have me (x : V) (hx : ‖x‖ ≤ t) := (en x (hx.trans hta)).le.trans hx
  refine ⟨⟨fun x hx => mg x hx,?_,?_⟩,⟨fun x hx => me x hx,?_,?_⟩,?_,
    fun x y hx hy => hadd x y (hx.trans hta) (hy.trans hta)⟩
  · intro x hx y hy h
    exact (eg x (le_trans hx hta)).symm.trans ((congrArg e h).trans (eg y (le_trans hy hta)))
  · intro x hx
    exact ⟨e x,me x hx,ge x (le_trans hx hta)⟩
  · intro x hx y hy h
    exact (ge x (le_trans hx hta)).symm.trans ((congrArg g h).trans (ge y (le_trans hy hta)))
  · intro x hx
    exact ⟨g x,mg x hx,eg x (le_trans hx hta)⟩
  · intro x hx
    have hxa := hx.trans (min_le_left _ _)
    rw [gn x hxa,en x hxa]
    exact ⟨Iff.rfl,Iff.rfl⟩

end Q484.AddGauss
