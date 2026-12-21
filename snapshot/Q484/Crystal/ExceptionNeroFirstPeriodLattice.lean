import Q484.Crystal.ExceptionNeroFirstPeriodKernel
namespace Q484.Crystal.NeroFirstCopy
open Matrix
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
set_option maxHeartbeats 800000
theorem firstPeriodLattice {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (exp : (Fin 2 → ℂ) →+ G) (exp' : (Fin 2 → ℂ) →+ H) (f : G →+ H)
    (A Ω Ω' : M₂) (R : Matrix (Fin 2) (Fin 2) ℤ) (Λ Λ' : ℤ × ℤ →+ ℂ)
    (inj : Function.Injective Λ')
    (u : Ω 0 0 = Λ (1,0)) (v : Ω 0 1 = Λ (0,1))
    (u' : Ω' 0 0 = Λ' (1,0)) (v' : Ω' 0 1 = Λ' (0,1))
    (α : ℂ) (a : A 0 0 = α) (b : A 0 1 = 0)
    (hΛ : ∀ x y : ℤ, α * Λ (x,y) =
       Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (source : ∀ j, exp (fun i => Ω i j) = 0)
    (target : ∀ v, exp' v = 0 → ∃ x y : ℤ,
      ∀ i, v i = Ω' i 0 * (x : ℂ) + Ω' i 1 * (y : ℂ))
    (natural : ∀ v, exp' (A.mulVec v) = f (exp v)) :
    A * Ω = Ω' * R.map (Int.castRingHom ℂ) := by
  refine firstPeriodKernel exp exp' f A Ω Ω' R Λ' inj ?_ ?_ source target natural
  · intro x y
    have e : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by ext <;> simp
    rw [u',v',e,map_add,map_zsmul,map_zsmul]
    simp [mul_comm]
  · intro j
    rw [Matrix.mul_apply,Fin.sum_univ_two,a,b,zero_mul,add_zero]
    fin_cases j
    · simpa [u] using hΛ 1 0
    · simpa [v] using hΛ 0 1
#print axioms firstPeriodLattice
end Q484.Crystal.NeroFirstCopy
