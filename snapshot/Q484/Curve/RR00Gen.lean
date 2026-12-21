import Q484.Curve.SectionTwelveDivisorEvaluate23

namespace Q484.Curve

theorem rr00Gen {X J : Type*} [AddCommGroup J]
    (a : X → J) (o : X) (D : AddSubgroup (X →₀ ℤ))
    (degree : ∀ d, d ∈ D ↔ d.sum (fun _ n => n) = 0)
    (principal : AddSubgroup D) (e : (D ⧸ principal) ≃+ J)
    (normalize : ∀ (x : X) (d : D),
      d.val = Finsupp.single x 1 - Finsupp.single o 1 →
      e (QuotientAddGroup.mk d) = a x - a o) :
    ∀ z : J, ∃ d : X →₀ ℤ, d.sum (fun _ n => n) = 0 ∧
      d.sum (fun x n => n • a x) = z := by
  classical
  let deg : (X →₀ ℤ) →ₗ[ℤ] ℤ :=
    Finsupp.lsum ℤ (fun _ : X => (LinearMap.id : ℤ →ₗ[ℤ] ℤ))
  have one (x : X) : deg (Finsupp.single x 1) = 1 := by
    simp [deg]
  let delta : X → D := fun x => ⟨Finsupp.single x 1 - Finsupp.single o 1, by
    apply (degree _).mpr
    change deg (Finsupp.single x 1 - Finsupp.single o 1) = 0
    rw [map_sub, one, one, sub_self]⟩
  intro z
  obtain ⟨d, hd⟩ := QuotientAddGroup.mk_surjective (e.symm z)
  exact ⟨d.val, (degree d.val).mp d.property,
    (sectionTwelveDivisorEvaluate23 a o D degree principal e delta
      (fun _ => rfl) (fun x => normalize x (delta x) rfl) d).trans
      ((congrArg e hd).trans (e.apply_symm_apply z))⟩

#print axioms rr00Gen
end Q484.Curve
