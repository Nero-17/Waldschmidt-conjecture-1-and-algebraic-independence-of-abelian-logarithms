import Mathlib

namespace Q484.PackSeven

variable {E X V α : Type*} [AddCommGroup E] [Module ℝ E]
    (F : α → E →ₗ[ℝ] (V → ℂ)) (Ω : α → Set V)
    (U : α → Set X) (e : α → X → V) (S : E → X → ℂ) (r : α → X → ℂ)

/- N6Kodaira: supply sep at the n6AtlasAdjoint call with the actual
section reading S, its injectivity and zero value, the covering domains,
chart maps and the frame identity for those same sections. -/
theorem n6AtlasFrameSeparation
    (cover : ∀ x, ∃ k, x ∈ U k)
    (maps : ∀ k x, x ∈ U k → e k x ∈ Ω k)
    (inj : Function.Injective S) (zero : S 0 = 0)
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x)) :
    ∀ u, (∀ k y, y ∈ Ω k → F k u y = 0) → u = 0 := by
  intro u hu
  apply inj
  rw [zero]
  funext x
  obtain ⟨k,hx⟩ := cover x
  change S u x = 0
  rw [frame k u x hx, hu k _ (maps k x hx), mul_zero]

/- For act and part use the actual inverse chart p and the global
partition ρ. Verify that L acts by multiplication on S and that each
frame factor is nonzero on its own domain. No relation outside the
corresponding chart is needed. -/
theorem n6AtlasFrameAction [Fintype α]
    (frame : ∀ k u x, x ∈ U k → S u x = r k x * F k u (e k x))
    (nz : ∀ k x, x ∈ U k → r k x ≠ 0)
    (p : α → V → X) (into : ∀ k y, y ∈ Ω k → p k y ∈ U k)
    (right : ∀ k y, y ∈ Ω k → e k (p k y) = y)
    (ρ : α → X → ℝ) (unitSum : ∀ x, ∑ l, ρ l x = 1)
    (L : α → E →ₗ[ℝ] E)
    (globalAct : ∀ l u x, S (L l u) x = (ρ l x : ℂ) * S u x) :
    let χ := fun k l y => ρ l (p k y)
    (∀ k l u y, y ∈ Ω k → F k (L l u) y = (χ k l y : ℂ) * F k u y) ∧
    (∀ k y, y ∈ Ω k → ∑ l, χ k l y = 1) := by
  intro χ
  refine ⟨?_,fun k y _ => unitSum (p k y)⟩
  intro k l u y hy
  have hx := into k y hy
  have eq := globalAct l u (p k y)
  rw [frame k (L l u) _ hx, frame k u _ hx, right k y hy] at eq
  apply mul_left_cancel₀ (nz k _ hx)
  exact eq.trans (mul_left_comm _ _ _)

#print axioms n6AtlasFrameSeparation
#print axioms n6AtlasFrameAction
end Q484.PackSeven
