import Q484.Crystal.ExceptionNeroFourOrdered
namespace Q484.Crystal
noncomputable section

def neroPhysicalRow (p q : Fin 4 → ℂ × ℂ) (r s : Fin 4 → Fin 5 → ℂ)
    (d : Fin 4) (ℓ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :=
  ℓ ![1,0] • neroFourRow p q (r d) + ℓ ![0,1] • neroFourRow p q (s d)

theorem exceptionNeroOrderedH (p q : Fin 4 → ℂ × ℂ) (r s : Fin 4 → Fin 5 → ℂ)
    {m J : ℕ} (d : Fin m → Fin 4) (v : Fin m → Fin 4 → Fin 2 → ℂ)
    (a : Fin J → Fin 2) (g : NeroSL ℂ) (ℓ : (Fin 2 → ℂ) →ₗ[ℂ] ℂ) :
    (∏ j, ℓ (neroPhysicalH p q r s d v a g j)) =
      (∏ i, neroPhysicalRow p q r s (d i) ℓ
        (fun b => ∏ j, g.val.mulVec (v i j) (b j))) *
      ∏ k, ℓ (Pi.single (a k) 1) := by
  have step (i : Fin m) :
      ℓ ![fourPolarRead p q (r (d i)) (fun j => g.val.mulVec (v i j)),
          fourPolarRead p q (s (d i)) (fun j => g.val.mulVec (v i j))] =
        neroPhysicalRow p q r s (d i) ℓ (fun b => ∏ j, g.val.mulVec (v i j) (b j)) := by
    rw [exceptionNeroColumnCoordinates]
    simp only [neroPhysicalRow, LinearMap.add_apply, LinearMap.smul_apply, smul_eq_mul,
      Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [← exceptionNeroFourRow p q (r (d i)) (fun j => g.val.mulVec (v i j)),
      ← exceptionNeroFourRow p q (s (d i)) (fun j => g.val.mulVec (v i j))]
  rw [Fin.prod_univ_add]
  simp only [neroPhysicalH, Fin.append_left, Fin.append_right, step]

#print axioms exceptionNeroOrderedH
end
end Q484.Crystal

