import Q484.Crystal.ExceptionNeroRationalMul
import Q484.Crystal.ExceptionNeroRationalUnique

open scoped TensorProduct
open MulOpposite
namespace Q484.Crystal.NeroFirstCopy

theorem rationalOpp {S D H : Type} [Ring S] [Ring D] [Ring H]
    [Algebra ℚ D] [Algebra ℚ H] (a : S →+ H)
    (e : (S ⊗[ℤ] ℚ) ≃+ D) (i : S →+* D)
    (agree : ∀ s, e (s ⊗ₜ[ℤ] (1 : ℚ)) = i s)
    (one : a 1 = 1) (mul : ∀ s t, a (s*t) = a t * a s) :
    ∃ p : Dᵐᵒᵖ →+* H, ∀ s, p (op (i s)) = a s := by
  obtain ⟨f,hf,_⟩ := rationalUnique a e i agree
  have hm := rationalMul e i agree f (by intro s t; rw [hf, hf, hf, mul])
  have h1 : f 1 = 1 := by simpa using (hf 1).trans one
  exact ⟨{ toFun := fun x => f x.unop
           map_zero' := map_zero f
           map_one' := h1
           map_add' := fun x y => map_add f x.unop y.unop
           map_mul' := fun x y => hm y.unop x.unop }, hf⟩

#print axioms rationalOpp
end Q484.Crystal.NeroFirstCopy
