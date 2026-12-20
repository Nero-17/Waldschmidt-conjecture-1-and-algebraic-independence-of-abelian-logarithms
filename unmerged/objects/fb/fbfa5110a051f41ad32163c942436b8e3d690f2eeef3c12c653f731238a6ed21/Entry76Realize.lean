import Q484.Katz.ChartTransfer

namespace Q484.Katz
open Filter

/-- A cofinite graph extension need not be specified to preserve the origin.
The translate by a single point of the patch detects its value there. -/
theorem entry76_realize {K : Type} [NormedField K] [DecidableEq K]
    (W : WeierstrassCurve K) [W.IsElliptic]
    {R : Type*} [Ring R] (act : R →+* AddMonoid.End W.toAffine.Point)
    (M : Type*) (eval : M → W.toAffine.Point → W.toAffine.Point)
    (extend : ∀ (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point),
      Dᶜ.Finite → regularOn W f D → ∃ m : M, ∀ x ∈ D, eval m x = f x)
    (rigid : ∀ m t c, (∀ᶠ x in cofinite, eval m (x + t) - eval m x = c) →
      ∀ x, eval m (x + t) - eval m x = c)
    (origin : ∀ m, eval m 0 = 0 → ∃ a : R, ∀ x, act a x = eval m x)
    (f : AddMonoid.End W.toAffine.Point) (D : Set W.toAffine.Point)
    (hd : Dᶜ.Finite) (hr : regularOn W f D) :
    ∃ a : R, ∀ x ∈ D, act a x = f x := by
  by_cases h : D.Nonempty
  · obtain ⟨t,ht⟩ := h
    obtain ⟨m,hm⟩ := extend f D hd hr
    have good : ∀ᶠ x in cofinite, x ∈ D := hd
    have inj : Function.Injective (fun x => x + t) := fun _ _ e => add_right_cancel e
    have he : ∀ᶠ x in cofinite, eval m (x + t) - eval m x = f t := by
      filter_upwards [good, inj.tendsto_cofinite.eventually good] with x hx hxt
      rw [hm _ hxt, hm _ hx, map_add, add_sub_cancel_left]
    have hzero := rigid m t (f t) he 0
    rw [zero_add, hm t ht, sub_eq_self] at hzero
    obtain ⟨a,ha⟩ := origin m hzero
    exact ⟨a,fun x hx => (ha x).trans (hm x hx)⟩
  · exact ⟨0,fun x hx => (h ⟨x,hx⟩).elim⟩

#print axioms entry76_realize
end Q484.Katz
