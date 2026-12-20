import Q484.HeightFull.MarkedUnitSectionLift
namespace Q484.Height.SigmaExtension
variable {B F T H : Type} [AddCommGroup B] [Field F] [Algebra F ℂ]
    [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)

theorem sectionDefect_of_frame (S : ℂ → ℂ) (log : B → ℂ)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    (coeff : T → ℂ)
    (axis : ∀ x : p.ker, coeff x.val = algebraMap F ℂ ((κ x).toMul : F))
    (norm : ∀ a, coeff (s a) = 1)
    (first : ∀ x y, coeff (x+y) = coeff x * coeff y *
      sigmaMultiply S (log (φ (p x))) (log (φ (p y))) (log q))
    (a b : H) : κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q := by
  let z : p.ker := ⟨s a + s b - s (a+b), by
    change p _ = 0
    rw [map_sub,map_add,hs,hs,hs,sub_self]⟩
  have hz : p z.val = 0 := z.property
  have eq : z.val + s (a+b) = s a + s b := sub_add_cancel _ _
  have hc := congrArg coeff eq
  rw [first,first,hz,map_zero,← realize,D.zero,hs,hs,norm,norm,norm] at hc
  change coeff z.val * 1 * algebraMap F ℂ 1 = 1 * 1 * _ at hc
  rw [map_one,mul_one,mul_one,one_mul,one_mul] at hc
  apply Additive.toMul.injective
  apply Units.ext
  apply (algebraMap F ℂ).injective
  exact (axis z).symm.trans (hc.trans (realize _ _ _).symm)

#print axioms sectionDefect_of_frame
end Q484.Height.SigmaExtension
