import Q484.HeightFull.ChosenGridAct
import Q484.HeightFull.OrbitCoverInteger
namespace Q484.Height
open Q484.Upper Q484.Crystal Q484.HeightGrid
noncomputable section
variable {N d : ℕ} [NeZero N] {A B : Type} [AddCommGroup A] [AddCommGroup B]
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (expE : (ℂ × ℂ) →+ A)
    (β : killedBy N B ≃+ ZMod N × ZMod N) (ι : B →+ A)
    (period : ∀ v : ℤ × ℤ, ι (β.symm ((v.1 : ZMod N),(v.2 : ZMod N))).val =
      expE (Ω ((v.1:ℂ)/N,(v.2:ℂ)/N)))
    (L : Type) [Field L] [IsAlgClosed L] [Algebra L ℂ]

include period in
theorem chosenPeriodExp (n : ℤ) (x y : ZMod N) :
    expE (Ω (-(n:ℂ) * ((x.val:ℂ)/N), -(n:ℂ) * ((y.val:ℂ)/N))) =
      ι (β.symm (-(n:ZMod N) * x, -(n:ZMod N) * y)).val := by
  have h := period (-n * (x.val:ℤ), -n * (y.val:ℤ))
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val,
    mul_div_assoc] at h
  exact h.symm

theorem chosenCenterExp (n : ℤ) (x : ZMod N) :
    Complex.exp ((2 * Real.pi * Complex.I) * (-(n:ℂ) * ((x.val:ℂ)/N))) =
      algebraMap L ℂ (((canonicalBettiRoot L N (NeZero.ne N)).symm (-(n:ZMod N) * x)).val.toMul : L) := by
  have h := orbit_root_lift N L (-n * (x.val:ℤ))
  simp only [Int.cast_mul, Int.cast_neg, Int.cast_natCast, ZMod.natCast_zmod_val] at h
  rw [h]
  congr 1
  ring

#print axioms chosenPeriodExp
#print axioms chosenCenterExp
end
end Q484.Height
