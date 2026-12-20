import Q484.HeightFull.MarkedUnitFrameDefect
import Q484.HeightFull.SigmaLineComplex
namespace Q484.Height.SigmaExtension
variable {B F T H : Type} [AddCommGroup B] [Field F] [Algebra F ℂ]
    [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)

theorem sectionDefect_of_cover (S : ℂ → ℂ) (log : B → ℂ)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {Λ quasi : ℤ × ℤ →+ ℂ} (h : SigmaPeriods S Λ quasi)
    (lift : T → ℂ → ℂ → ℂ → Prop)
    (lifts : ∀ y, ∃ z t γ, lift y z t γ)
    (add : ∀ y z t γ y' z' t' γ', lift y z t γ → lift y' z' t' γ' →
      lift (y+y') (z+z') (t+t') (γ+γ'))
    (sub : ∀ y z t γ y' z' t' γ', lift y z t γ → lift y' z' t' γ' →
      lift (y-y') (z-z') (t-t') (γ-γ'))
    (kernel : ∀ z t γ, lift 0 z t γ → ∃ (a : ℤ × ℤ) (n : ℤ),
      z = Λ a ∧ t = quasi a ∧ γ = n * (2 * Real.pi * Complex.I))

    {C : Type} [AddCommGroup C]
    (u : ℂ →+ C) (ι : B →+ C)
    (law : ∀ a, u (log a) = ι a)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (point : ∀ y z t γ, lift y z t γ → u z = ι (φ (p y)))
    (torus : ∀ m, lift (κ.symm m).val 0 0 (Complex.log (algebraMap F ℂ (m.toMul : F))))
    (chart : ∀ a, ∃ z t γ, lift (s a) z t γ ∧ Complex.exp (γ-t*log q) = sigmaInverse S z (log q))
    (a b : H) : κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q := by
  obtain ⟨coeff,_,axis,formula,first⟩ := lineComplex h log q (φ.comp p) lift lifts add sub kernel
    u ι law exactness point (fun m => (κ.symm m).val) torus
  refine D.sectionDefect_of_frame q p κ s hs φ S log realize coeff ?_ ?_ first a b
  · intro x
    simpa only [AddEquiv.symm_apply_apply] using axis (κ x)
  · intro a
    obtain ⟨z,t,γ,hz,he⟩ := chart a
    have hc := formula _ _ _ _ hz
    rw [← he] at hc
    exact mul_right_cancel₀ (Complex.exp_ne_zero _) (hc.trans (one_mul _).symm)

#print axioms sectionDefect_of_cover
end Q484.Height.SigmaExtension
