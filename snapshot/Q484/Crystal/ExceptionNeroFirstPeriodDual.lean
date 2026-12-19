import Mathlib

namespace Q484.Crystal.NeroFirstCopy

/-- The dual kernel on the quotient is the image of the full degree torsion. -/
theorem firstPeriodDualKernel {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (q : E →+ F) (dual : F →+ E) (m : ℕ)
    (left : ∀ x, dual (q x) = m^2 • x) (right : ∀ y, q (dual y) = m^2 • y)
    (onto : Function.Surjective q) (y : F) :
    dual y = 0 ↔ m^2 • y = 0 ∧ ∃ x, m^2 • x = 0 ∧ q x = y := by
  constructor
  · intro hy
    obtain ⟨x,hx⟩ := onto y
    exact ⟨by rw [← right,hy,map_zero],x,by rw [← left,hx,hy],hx⟩
  · rintro ⟨_,x,hx,rfl⟩
    exact (left x).trans hx

/-- Pull the kernel back to the complex uniformizing space. -/
theorem firstPeriodDualLattice {E F : Type*} [AddCommGroup E] [AddCommGroup F]
    (q : E →+ F) (dual : F →+ E) (m : ℕ)
    (left : ∀ x, dual (q x) = m^2 • x) (right : ∀ y, q (dual y) = m^2 • y)
    (onto : Function.Surjective q)
    (exp : (Fin 2 → ℂ) →+ E) (exp' : (Fin 2 → ℂ) →+ F)
    (cover : Function.Surjective exp) (A : Matrix (Fin 2) (Fin 2) ℂ)
    (natural : ∀ v, exp' (A.mulVec v) = q (exp v)) (w : Fin 2 → ℂ) :
    dual (exp' w) = 0 ↔ ∃ v, exp (m^2 • v) = 0 ∧ exp' (A.mulVec v - w) = 0 := by
  constructor
  · intro h
    obtain ⟨_,x,hx,he⟩ := (firstPeriodDualKernel q dual m left right onto _).mp h
    obtain ⟨v,rfl⟩ := cover x
    exact ⟨v,by rw [map_nsmul,hx],by rw [map_sub,natural,he,sub_self]⟩
  · rintro ⟨v,hv,he⟩
    rw [map_sub,natural,sub_eq_zero] at he
    rw [← he,left,← map_nsmul,hv]

#print axioms firstPeriodDualKernel
#print axioms firstPeriodDualLattice
end Q484.Crystal.NeroFirstCopy
