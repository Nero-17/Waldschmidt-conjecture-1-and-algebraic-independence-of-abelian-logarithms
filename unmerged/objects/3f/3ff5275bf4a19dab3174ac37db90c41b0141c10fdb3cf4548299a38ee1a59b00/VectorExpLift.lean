import Q484.HeightFull.GridVectorDivision

namespace Q484.Height.MarkedProjection
variable {A T : Type} [AddCommGroup A] [AddCommGroup T]
  (l i : ℂ →+ T)

def vectorExpLift : (ℂ × ℂ) →+ T where
  toFun x := l x.1 + i x.2
  map_zero' := by simp
  map_add' x y := by simp [add_add_add_comm]

theorem vectorExpVertical (inj : Function.Injective i) (c : ℂ)
    (h : vectorExpLift l i (0,c) = 0) : c = 0 := by
  apply inj
  simpa [vectorExpLift] using h

variable {Λ quasi : ℤ × ℤ →+ ℂ}
  (period : ∀ v, l (Λ v) = i (-quasi v))
include period in
theorem vectorExpPeriod (v : ℤ × ℤ) :
    vectorExpLift l i (Λ v,quasi v) = 0 := by
  change l (Λ v) + i (quasi v) = 0
  rw [period,map_neg,neg_add_cancel]

variable (u : ℂ →+ A)
include period in
theorem vectorExpKernel (inj : Function.Injective i)
    (π : T →+ A) (lift : ∀ z, π (l z) = u z) (vert : ∀ t, π (i t) = 0)
    (exactness : ∀ z, u z = 0 ↔ ∃ v, Λ v = z) (z t : ℂ) :
    vectorExpLift l i (z,t) = 0 ↔ ∃ v, Λ v = z ∧ quasi v = t := by
  constructor
  · intro h
    change l z + i t = 0 at h
    have hz := congrArg π h
    rw [map_add,lift,vert,add_zero,map_zero] at hz
    obtain ⟨v,rfl⟩ := (exactness z).mp hz
    rw [period,map_neg,neg_add_eq_zero] at h
    exact ⟨v,rfl,inj h⟩
  · rintro ⟨v,rfl,rfl⟩
    exact vectorExpPeriod l i period v

theorem vectorExpChart (s : A → T) (ζ : ℂ → ℂ) (z b : ℂ)
    (chart : l z = s (u z) + i (-ζ z)) :
    vectorExpLift l i (z,b + ζ z) = s (u z) + i b := by
  change l z + i (b + ζ z) = _
  rw [chart,map_add,map_neg]
  abel

#print axioms vectorExpVertical
#print axioms vectorExpPeriod
#print axioms vectorExpKernel
#print axioms vectorExpChart
end Q484.Height.MarkedProjection
