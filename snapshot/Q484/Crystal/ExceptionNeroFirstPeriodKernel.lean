import Mathlib
namespace Q484.Crystal.NeroFirstCopy
open Matrix
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ

theorem firstPeriodKernel {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (exp : (Fin 2 → ℂ) →+ G) (exp' : (Fin 2 → ℂ) →+ H) (f : G →+ H)
    (A Ω Ω' : M₂) (R : Matrix (Fin 2) (Fin 2) ℤ) (Λ : ℤ × ℤ →+ ℂ)
    (inj : Function.Injective Λ)
    (row : ∀ x y : ℤ, Ω' 0 0 * (x : ℂ) + Ω' 0 1 * (y : ℂ) = Λ (x,y))
    (integral : ∀ j, (A * Ω) 0 j = Λ (R 0 j,R 1 j))
    (source : ∀ j, exp (fun i => Ω i j) = 0)
    (target : ∀ v, exp' v = 0 → ∃ x y : ℤ,
      ∀ i, v i = Ω' i 0 * (x : ℂ) + Ω' i 1 * (y : ℂ))
    (natural : ∀ v, exp' (A.mulVec v) = f (exp v)) :
    A * Ω = Ω' * R.map (Int.castRingHom ℂ) := by
  ext i j
  have h : exp' (A.mulVec (fun t => Ω t j)) = 0 := by
    rw [natural,source,map_zero]
  obtain ⟨x,y,hv⟩ := target _ h
  have e : (x,y) = (R 0 j,R 1 j) := by
    apply inj
    rw [← row,← integral]
    exact (hv 0).symm
  obtain ⟨rfl,rfl⟩ := Prod.mk.inj e
  have he : (A * Ω) i j = Ω' i 0 * (R 0 j : ℂ) + Ω' i 1 * (R 1 j : ℂ) := hv i
  rw [he,Matrix.mul_apply,Fin.sum_univ_two]
  simp

#print axioms firstPeriodKernel
end Q484.Crystal.NeroFirstCopy
