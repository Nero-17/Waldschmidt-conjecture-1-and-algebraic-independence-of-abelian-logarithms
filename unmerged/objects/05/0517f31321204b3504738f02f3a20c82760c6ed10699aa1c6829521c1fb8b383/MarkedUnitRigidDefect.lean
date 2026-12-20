import Q484.HeightFull.RigidAnalyticFrame
import Q484.HeightFull.MarkedUnitFrameDefect
namespace Q484.Height.SigmaExtension
variable {B F T H : Type} [AddCommGroup B] [Field F] [Algebra F ℂ]
    [AddCommGroup T] [AddCommGroup H]
    (D : SigmaExtension B F) (q : B) (p : T →+ H) (κ : p.ker ≃+ Additive Fˣ)
    (s : H → T) (hs : ∀ a, p (s a) = a) (φ : H →+ B)

theorem sectionDefect_of_rigid (S : ℂ → ℂ) (log : B → ℂ)
    (realize : ∀ a b c, algebraMap F ℂ ((D.μ a b c).toMul : F) =
      sigmaMultiply S (log a) (log b) (log c))
    {C : Type} [AddCommGroup C] {Λ quasi : ℤ × ℤ →+ ℂ}
    (h : SigmaPeriods S Λ quasi)
    (fund : ∃ K : Set ℂ, IsCompact K ∧ ∀ w, ∃ z ∈ K, ∃ a, w = z + Λ a)
    (u : ℂ →+ C) (ι : B →+ C) (law : ∀ a, u (log a) = ι a)
    (exactness : ∀ z, u z = 0 ↔ ∃ a, Λ a = z)
    (value : T → ℂ → ℂ)
    (shift : ∀ y z, u z = ι (φ (p y)) → ∀ a, value y (z + Λ a) =
      value y z * Complex.exp (-(quasi a*log q)))
    (M : ℂ → ℂ → ℂ) (smooth : ∀ v, Differentiable ℂ (fun z => M z v))
    (per : ∀ z v a, M (z + Λ a) v = M z v) (axis : ∀ v, M 0 v = 1)
    (mul : ∀ y x z v, u z = ι (φ (p y)) → u v = ι (φ (p x)) →
      value (y+x) (z+v) = value y z * value x v * M z v)
    (unit : ∀ y : p.ker, value y.val 0 = algebraMap F ℂ ((κ y).toMul : F))
    (chart : ∀ a, value (s a) (log (φ a)) = sigmaInverse S (log (φ a)) (log q))
    (a b : H) : κ ⟨s a + s b - s (a+b), by
      change p _ = 0
      rw [map_sub,map_add,hs,hs,hs,sub_self]⟩ = D.μ (φ a) (φ b) q := by
  let π := ι.comp (φ.comp p)
  let l := fun y => log (φ (p y))
  have hl : ∀ y, u (l y) = π y := fun _ => law _
  have coord := rigidCoeff_value h u π exactness l hl (log q) value shift
  refine D.sectionDefect_of_frame q p κ s hs φ S log realize (rigidCoeff l (log q) value S)
    ?_ ?_ ?_ a b
  · intro x
    have e := coord x.val 0 (by
      change u 0 = ι (φ (p x.val))
      rw [show p x.val = 0 from x.property,map_zero,map_zero,map_zero])
    rw [h.axis,mul_one,unit] at e
    exact e
  · intro x
    have e := coord (s x) (log (φ x)) (by change _ = ι (φ (p (s x))); rw [hs,law])
    rw [chart] at e
    exact mul_right_cancel₀ (div_ne_zero (mul_ne_zero (h.nz _) (h.nz _)) (h.nz _))
      (e.trans (one_mul _).symm)
  · intro x y
    have e := rigidCoeff_cube h fund u π exactness l hl (log q) value shift M smooth per axis mul 0 x y
    rw [cubeValue_sigma h] at e
    exact e

#print axioms sectionDefect_of_rigid
end Q484.Height.SigmaExtension
