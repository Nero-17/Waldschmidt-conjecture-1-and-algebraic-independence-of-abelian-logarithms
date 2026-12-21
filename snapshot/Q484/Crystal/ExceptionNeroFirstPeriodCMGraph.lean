import Q484.CrystalFull.LiftGraph
namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Filter MvPolynomial

theorem firstPeriodCMGraph (W : WeierstrassCurve ℂ) [W.IsElliptic]
    (u : ℂ) (hu : u^2 + u + 1 = 0)
    (fc : AddMonoid.End W.toAffine.Point)
    (act : ∀ x y (h : W.toAffine.Nonsingular x y),
      ∃ h', fc (.some x y h) = .some (u*x) y h')
    (pt : ∃ y, W.toAffine.Nonsingular 1 y) :
    (∃ T, represents W T fc) ∧ (∀ x, fc (fc (fc x)) = x) ∧ (∃ x, fc x ≠ x) := by
  refine ⟨⟨fun b => if b.1 then 1 else if b.2 then X true else C u * X false, ?_⟩,?_,?_⟩
  · have h : ∀ᶠ p in cofinite, p ∈ affineOpen W.toAffine := affineOpen_finite W.toAffine
    unfold represents
    filter_upwards [h] with p hp
    cases p with
    | zero => exact (hp rfl).elim
    | some x y hx =>
      obtain ⟨h',eq⟩ := act x y hx
      rw [eq]
      refine ⟨hp,fun i => by simp,by simp [affineOpen],?_⟩
      intro i
      cases i <;> simp [affineCoords]
  · intro p
    cases p with
    | zero => change fc (fc (fc 0)) = 0; simp
    | some x y hx =>
      obtain ⟨h₁,e₁⟩ := act x y hx
      obtain ⟨h₂,e₂⟩ := act _ _ h₁
      obtain ⟨h₃,e₃⟩ := act _ _ h₂
      rw [e₁,e₂,e₃]
      apply affineCoords_inj W.toAffine (by simp [affineOpen]) (by simp [affineOpen])
      funext i
      cases i
      · change u * (u * (u * x)) = x
        linear_combination (u-1)*x*hu
      · rfl
  · obtain ⟨y,h⟩ := pt
    obtain ⟨h',eq⟩ := act 1 y h
    refine ⟨.some 1 y h,?_⟩
    rw [eq]
    intro he
    have e : u * 1 = 1 := congrArg (fun p => affineCoords W.toAffine p false) he
    rw [mul_one] at e
    norm_num [e] at hu

#print axioms firstPeriodCMGraph
end Q484.Crystal.NeroFirstCopy
