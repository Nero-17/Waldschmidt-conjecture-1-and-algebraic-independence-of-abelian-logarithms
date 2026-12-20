import Mathlib

namespace Q484.JointCrystal

theorem entry75LatticeExpand (Λ : ℤ × ℤ →+ ℂ) (a b : ℤ) :
    Λ (a,b) = (a:ℂ)*Λ (1,0) + (b:ℂ)*Λ (0,1) := by
  have eq : (a,b) = a • ((1,0) : ℤ × ℤ) + b • ((0,1) : ℤ × ℤ) := by
    ext <;> simp [zsmul_eq_mul]
  rw [eq,map_add,map_zsmul,map_zsmul,zsmul_eq_mul,zsmul_eq_mul]

theorem entry75LatticeAction {G : Type*} [AddCommGroup G]
    (Λ : ℤ × ℤ →+ ℂ) (exp : ℂ →+ G) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (t : ℂ) (f : G →+ G) (hf : ∀ z, exp (t*z) = f (exp z)) :
    ∃! X : Matrix (Fin 2) (Fin 2) ℤ, ∀ j : Fin 2,
      t * Λ (if j = 0 then (1,0) else (0,1)) =
        (X 0 j : ℂ)*Λ (1,0) + (X 1 j : ℂ)*Λ (0,1) := by
  have h (j : Fin 2) : ∃ z, Λ z = t * Λ (if j = 0 then (1,0) else (0,1)) := by
    apply (exactness _).mp
    rw [hf,(exactness _).mpr ⟨_,rfl⟩,map_zero]
  choose z hz using h
  let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of fun i j =>
    if i = 0 then (z j).1 else (z j).2
  refine ⟨X,fun j => (hz j).symm.trans (entry75LatticeExpand Λ (z j).1 (z j).2),?_⟩
  intro Y hY
  have eq (j : Fin 2) : (Y 0 j,Y 1 j) = z j :=
    hinj ((entry75LatticeExpand Λ _ _).trans ((hY j).symm.trans (hz j).symm))
  ext i j
  fin_cases i
  · exact congrArg Prod.fst (eq j)
  · exact congrArg Prod.snd (eq j)

#print axioms entry75LatticeAction
end Q484.JointCrystal

