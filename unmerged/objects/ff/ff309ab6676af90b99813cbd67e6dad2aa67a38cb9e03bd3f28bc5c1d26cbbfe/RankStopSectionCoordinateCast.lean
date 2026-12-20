import Q484.HeightFull.SigmaExtensionFrame
namespace Q484.Height.SigmaExtension
variable {A L C : Type} [AddCommGroup A] [AddCommGroup C] [Field L]
  (E : SigmaExtension A L)
theorem rankStopSectionCoordinateCast [Algebra L ℂ] (ι : A →+ C) (u v : ℂ →+ C)
    (eq : ∀ x, u x = v x) (S : ℂ → ℂ) (log : A → ℂ)
    (law : ∀ a, v (log a) = ι a)
    (realize : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
      sigmaMultiply S (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (eu : ∀ z, u z = 0 ↔ ∃ a, Λ a = z) (ev : ∀ z, v z = 0 ↔ ∃ a, Λ a = z) :
    (E.coordinates ι u S log (fun x => (eq _).trans (law x)) realize h eu).value =
    (E.coordinates ι v S log law realize h ev).value := by
  have e : u = v := AddMonoidHom.ext eq
  subst u
  rfl
#print axioms rankStopSectionCoordinateCast
end Q484.Height.SigmaExtension
