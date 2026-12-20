import Q484.HeightFull.VectorSectionLift
import Q484.HeightFull.VectorExpLift
import Q484.HeightFull.SigmaChordFormula

namespace Q484.Height.MarkedProjection
open SigmaPeriods Q484.HeightGrid
variable {A T : Type} [AddCommGroup A] [AddCommGroup T]
  {S X Y ζ g : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ}

theorem vectorUniformChart (h : SigmaPeriods S Λ η) (d : SlopeDisc S g X Y ζ ⊤)
    (u : ℂ →+ A) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (zeroes : ∀ z, S z = 0 ↔ u z = 0) (inj : Function.Injective Λ)
    (s : A → T) (i : ℂ →+ T) (π : T →+ A) (hi : Function.Injective i)
    (vert : ∀ c, π (i c) = 0) (proj : ∀ a, π (s a) = a) (s0 : s 0 = 0)
    (chord : ∀ z w, u z ≠ 0 → u w ≠ 0 → u (z+w) ≠ 0 →
      s (u z) + s (u w) = s (u (z+w)) - i (coverSlope X Y z w)) :
    ∃ expV : (ℂ × ℂ) →+ T, (∀ c, expV (0,c) = 0 → c = 0) ∧
      (∀ v, expV (Λ v,η v) = 0) ∧
      (∀ z t, expV (z,t) = 0 ↔ ∃ v, Λ v = z ∧ η v = t) ∧
      (∀ z t, π (expV (z,t)) = u z) ∧
      ∀ z b, u z ≠ 0 → expV (z,b + ζ z) = s (u z) + i b := by
  have reg (z) (hz : u z ≠ 0) : extendedZeta S Λ η z = ζ z := by
    have hn := mt (zeroes z).mp hz
    rw [extendedZeta,ite_eq_right hn,(d.ds z trivial hn).deriv,mul_div_cancel_right₀ _ hn]
  obtain ⟨l,hl,period⟩ := vectorSectionLift h u exactness zeroes inj s i s0 (by
    intro z w hz hw ha
    rw [chord z w hz hw ha,coverSlope_eq d h.simple z w (mt (zeroes z).mp hz)
      (mt (zeroes w).mp hw) (mt (zeroes _).mp ha),reg z hz,reg w hw,reg _ ha])
  have lift (z) : π (l z) = u z := by rw [hl,map_sub,proj,vert,sub_zero]
  refine ⟨vectorExpLift l i,vectorExpVertical l i hi,vectorExpPeriod l i period,
    vectorExpKernel l i period u hi π lift vert exactness,?_,?_⟩
  · intro z t
    change π (l z + i t) = u z
    rw [map_add,lift,vert,add_zero]
  · intro z b hz
    apply vectorExpChart l i u s ζ z b
    rw [hl,reg z hz,map_neg,sub_eq_add_neg]

#print axioms vectorUniformChart
end Q484.Height.MarkedProjection
