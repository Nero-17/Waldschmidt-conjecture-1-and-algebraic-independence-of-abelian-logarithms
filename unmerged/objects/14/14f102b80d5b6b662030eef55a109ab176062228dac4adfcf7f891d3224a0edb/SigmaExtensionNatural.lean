import Q484.HeightFull.SigmaExtensionDescent
namespace Q484.Height.SigmaExtension
variable {A L G Γ : Type} [AddCommGroup A] [Field L] [Algebra L ℂ] [AddCommGroup G]
    [Group Γ] [DistribMulAction Γ A] [DistribMulAction Γ G]
    [DistribMulAction Γ (Additive Lˣ)] (E : SigmaExtension A L) (b : A)
    (inc : Additive Lˣ →+ G) (p : G →+ A) (ker : p.ker = inc.range)

include ker in
theorem line_equivariant_section [Infinite A]
    (r : G → Additive Lˣ) (unit : ∀ m, r (inc m) = m)
    (law : ∀ y z, r (y+z) = r y + r z + E.μ (p y) (p z) b)
    (rC : G → ℂ) (hr : ∀ y, algebraMap L ℂ ((r y).toMul : L) = rC y)
    (g : Γ) (hi : ∀ m, g • inc m = inc (g • m))
    (hp : ∀ x, p (g • x) = g • p x)
    (equiv : ∀ a c, E.μ (g • a) (g • c) b = g • E.μ a c b)
    (bad : Set A) (finite : bad.Finite)
    (s : A → G) (section₁ : ∀ a ∉ bad, p (s a) = a)
    (natural : ∀ a, a ∉ bad → g • a ∉ bad → g • s a = s (g • a))
    (norm : ∀ a ∉ bad, rC (s a) = 1) (x : G) :
    r (g • x) = g • r x := by
  have hf : (bad ∪ ((fun a => g • a) ⁻¹' bad)).Finite :=
    finite.union (finite.preimage (MulAction.injective g).injOn)
  apply E.line_equivariant_one b inc p ker r unit law rC hr g hi hp equiv _ hf _ x
  intro a ha
  have h : a ∉ bad := fun e => ha (Or.inl e)
  have hg : g • a ∉ bad := fun e => ha (Or.inr e)
  exact ⟨s a,section₁ a h,norm a h,by rw [natural a h hg,norm _ hg]⟩

end Q484.Height.SigmaExtension
