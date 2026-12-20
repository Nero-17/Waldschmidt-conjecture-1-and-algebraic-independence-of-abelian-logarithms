import Mathlib
namespace Q484.JointCrystal
open Filter Topology
def entry75GermValue (z : ℂ) (f : ℂ → ℂ) (a : ℂ) : Prop :=
  ∃ g : ℂ → ℂ, AnalyticAt ℂ g z ∧ g z = a ∧ ∀ᶠ w in 𝓝[≠] z, f w = g w

namespace entry75GermValue
variable {z a b : ℂ} {f g k : ℂ → ℂ}

theorem of_eq (hf : AnalyticAt ℂ f z) (e : ∀ᶠ w in 𝓝[≠] z, k w = f w) :
    entry75GermValue z k (f z) := ⟨f,hf,rfl,e⟩

theorem of_const (h : ∀ᶠ w in 𝓝[≠] z, f w = a) : entry75GermValue z f a :=
  ⟨fun _ => a,analyticAt_const,rfl,h⟩

theorem add (h : entry75GermValue z f a) (i : entry75GermValue z g b)
    (e : ∀ᶠ w in 𝓝[≠] z, k w = f w + g w) : entry75GermValue z k (a + b) := by
  obtain ⟨u,hu,rfl,eu⟩ := h
  obtain ⟨v,hv,rfl,ev⟩ := i
  refine ⟨fun w => u w + v w,hu.add hv,rfl,?_⟩
  filter_upwards [e,eu,ev] with w hw he hf
  rw [hw,he,hf]

theorem sub (h : entry75GermValue z f a) (i : entry75GermValue z g b)
    (e : ∀ᶠ w in 𝓝[≠] z, k w = f w - g w) : entry75GermValue z k (a - b) := by
  obtain ⟨u,hu,rfl,eu⟩ := h
  obtain ⟨v,hv,rfl,ev⟩ := i
  refine ⟨fun w => u w - v w,hu.sub hv,rfl,?_⟩
  filter_upwards [e,eu,ev] with w hw he hf
  rw [hw,he,hf]

theorem mul (h : entry75GermValue z f a) (i : entry75GermValue z g b)
    (e : ∀ᶠ w in 𝓝[≠] z, k w = f w * g w) : entry75GermValue z k (a * b) := by
  obtain ⟨u,hu,rfl,eu⟩ := h
  obtain ⟨v,hv,rfl,ev⟩ := i
  refine ⟨fun w => u w * v w,hu.mul hv,rfl,?_⟩
  filter_upwards [e,eu,ev] with w hw he hf
  rw [hw,he,hf]

theorem neg (h : entry75GermValue z f a)
    (e : ∀ᶠ w in 𝓝[≠] z, k w = -f w) : entry75GermValue z k (-a) := by
  obtain ⟨u,hu,rfl,eu⟩ := h
  refine ⟨fun w => -u w,hu.neg,rfl,?_⟩
  filter_upwards [e,eu] with w hw he
  rw [hw,he]

theorem const_mul (h : entry75GermValue z f a)
    (e : ∀ᶠ w in 𝓝[≠] z, k w = b * f w) : entry75GermValue z k (b*a) :=
  mul (f := fun _ => b) (of_const (Eventually.of_forall fun _ => rfl)) h e
end entry75GermValue
#print axioms entry75GermValue.const_mul
end Q484.JointCrystal
