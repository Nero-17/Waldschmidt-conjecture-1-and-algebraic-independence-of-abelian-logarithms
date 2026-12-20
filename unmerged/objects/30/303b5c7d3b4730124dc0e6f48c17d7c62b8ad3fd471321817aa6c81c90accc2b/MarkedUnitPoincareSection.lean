import Q484.HeightFull.MarkedUnitPoincareLaw
import Q484.HeightFull.MarkedUnitLineNormalize
namespace Q484.Height.PoincareCover
open SigmaExtension
variable {A G C L : Type} [AddCommGroup A] [AddCommGroup G] [AddCommGroup C]
  [Field L] [Algebra L ℂ] [Infinite A]
  {S : ℂ → ℂ} {Λ η : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ η)
  (u : ℂ →+ C) (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
  (E : SigmaExtension A L) (q : A) (log : A → ℂ)
  (realize : ∀ a b c, algebraMap L ℂ ((E.μ a b c).toMul : L) =
    sigmaMultiply S (log a) (log b) (log c))
  (inc : Additive Lˣ →+ G) (p : G →+ A) (ker : p.ker = inc.range)
  (surj : Function.Surjective p)

include h exactness realize ker surj in
theorem normalizedSection (v : G → Lift)
    (base : ∀ y, u (v y).z = u (log (p y)))
    (mark : ∀ y, (v y).w = log q)
    (axis : ∀ a, (fibre S u).r (v (inc a))
      ⟨0,log q,unitComplex a,unitComplex_ne_zero a⟩)
    (mul : ∀ x y, (fibre S u).r (v (x+y)) (first (v x) (v y)))
    (bad : Set A) (finite : bad.Finite)
    (chart : ∀ a ∉ bad, ∃ x, p x = a ∧
      (fibre S u).r (v x) (sectionLift h (log a) (log q))) :
    ∃ s : A → G, (∀ a, p (s a) = a) ∧ (∀ a, coeff S (v (s a)) = 1) ∧
      (∀ a y, p y = a → coeff S (v y) = 1 → y = s a) ∧
      ∀ a b, s a + s b - s (a+b) = inc (E.μ a b q) := by
  have ce {x y : Lift} (e : (fibre S u).r x y) : coeff S x = coeff S y :=
    congrArg (fun t : C × C × ℂ => t.2.2) e
  have un (a : Additive Lˣ) : coeff S (v (inc a)) = unitComplex a := by
    rw [ce (axis a)]
    change unitComplex a / sigmaInverse S 0 (log q) = _
    rw [h.axis,div_one]
  have law (x y : G) : coeff S (v (x+y)) = coeff S (v x) * coeff S (v y) *
      algebraMap L ℂ ((E.μ (p x) (p y) q).toMul : L) := by
    rw [ce (mul x y),first_coeff h _ _ ((mark x).trans (mark y).symm),mark,realize,
      h.mult_replace u exactness (base x) (base y) rfl]
  obtain ⟨r,hr,unit,add⟩ := E.line_descent q inc p ker (fun y => coeff S (v y)) un law
    bad finite (by
      intro a ha
      obtain ⟨x,hx,e⟩ := chart a ha
      exact ⟨x,hx,(ce e).trans (section_normalized h _ _)⟩)
  obtain ⟨s,hs,h0,unique,defect⟩ := E.line_normalize q inc p r ker unit add surj
  refine ⟨s,hs,?_,?_,defect⟩
  · intro a
    rw [← hr,h0]
    exact map_one _
  · intro a y hy eq
    apply unique a y hy
    apply unitComplex_injective
    exact ((hr y).trans eq).trans (map_one (algebraMap L ℂ)).symm

#print axioms normalizedSection
end Q484.Height.PoincareCover
