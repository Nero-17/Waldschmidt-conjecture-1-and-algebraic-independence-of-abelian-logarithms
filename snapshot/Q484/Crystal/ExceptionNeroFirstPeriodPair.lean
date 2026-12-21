import Q484.Crystal.ExceptionNeroFirstPeriodLattice
namespace Q484.Crystal.NeroFirstCopy
local notation "M₂" => Matrix (Fin 2) (Fin 2) ℂ
def firstPairExp {G : Type} [AddCommGroup G] (e : ℂ × ℂ →+ G) : (Fin 2 → ℂ) →+ G where
  toFun v := e (v 0,v 1)
  map_zero' := e.map_zero
  map_add' v w := e.map_add (v 0,v 1) (w 0,w 1)

theorem firstPeriodPair {G H : Type} [AddCommGroup G] [AddCommGroup H]
    (e : ℂ × ℂ →+ G) (e' : ℂ × ℂ →+ H) (f : G →+ H)
    (A : M₂) (R : Matrix (Fin 2) (Fin 2) ℤ) (Λ Λ' η η' : ℤ × ℤ →+ ℂ)
    (inj : Function.Injective Λ')
    (α : ℂ) (a : A 0 0 = α) (b : A 0 1 = 0)
    (hΛ : ∀ x y : ℤ, α * Λ (x,y) =
       Λ' (R 0 0*x + R 0 1*y,R 1 0*x + R 1 1*y))
    (source : ∀ v, e (Λ v,η v) = 0)
    (target : ∀ z w, e' (z,w) = 0 ↔ ∃ v, Λ' v = z ∧ η' v = w)
    (natural : ∀ z w, e' (A 0 0*z + A 0 1*w,A 1 0*z + A 1 1*w) = f (e (z,w))) :
    A * !![Λ (1,0),Λ (0,1);η (1,0),η (0,1)] =
      !![Λ' (1,0),Λ' (0,1);η' (1,0),η' (0,1)] * R.map (Int.castRingHom ℂ) := by
  refine firstPeriodLattice (firstPairExp e) (firstPairExp e') f A _ _ R Λ Λ' inj
    rfl rfl rfl rfl α a b hΛ ?_ ?_ ?_
  · intro j
    fin_cases j
    · exact source (1,0)
    · exact source (0,1)
  · intro v hv
    obtain ⟨⟨x,y⟩,hx,hy⟩ := (target (v 0) (v 1)).mp hv
    have lin (l : ℤ × ℤ →+ ℂ) : l (x,y) = l (1,0) * x + l (0,1) * y := by
      have h : (x,y) = x • ((1,0) : ℤ × ℤ) + y • ((0,1) : ℤ × ℤ) := by ext <;> simp
      rw [h,map_add,map_zsmul,map_zsmul]
      simp [mul_comm]
    refine ⟨x,y,fun i => ?_⟩
    fin_cases i
    · exact hx.symm.trans (lin Λ')
    · exact hy.symm.trans (lin η')
  · intro v
    simpa only [firstPairExp,AddMonoidHom.coe_mk,ZeroHom.coe_mk,Matrix.mulVec,
      dotProduct,Fin.sum_univ_two] using natural (v 0) (v 1)
#print axioms firstPeriodPair
end Q484.Crystal.NeroFirstCopy
