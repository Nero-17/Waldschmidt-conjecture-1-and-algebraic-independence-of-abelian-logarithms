import Q484.JointCrystal.Entry75LatticeAction
import Q484.JointCrystal.Entry75QuasiShift

namespace Q484.JointCrystal
set_option maxHeartbeats 1500000

noncomputable def entry75LatticePeriods (Λ η : ℤ × ℤ →+ ℂ) : Matrix (Fin 2) (Fin 2) ℂ :=
  !![Λ (1,0), Λ (0,1); η (1,0), η (0,1)]

theorem entry75ComplexFrame {G : Type*} [AddCommGroup G]
    (exp : ℂ →+ G) (Λ η : ℤ × ℤ →+ ℂ)
    (onto : Function.Surjective exp) (hinj : Function.Injective Λ)
    (exactness : ∀ v, exp v = 0 ↔ ∃ z, Λ z = v)
    (A : Matrix (Fin 2) (Fin 2) ℂ) (hol : A 0 1 = 0)
    (f : G →+ G) (ne : f ≠ 0) (hf : ∀ z, exp (A 0 0*z) = f (exp z))
    (ζ : ℂ → ℂ) (error : G → ℂ)
    (hζ : ∀ z, exp z ≠ 0 → ∀ x, ζ (z + Λ x) = ζ z + η x)
    (he : ∀ z, exp z ≠ 0 → exp (A 0 0*z) ≠ 0 →
      ζ (A 0 0*z) = A 1 0*z + A 1 1*ζ z + error (exp z))
    (sign : ℤ) (hsign : sign ≠ 0)
    (legendre : η (1,0)*Λ (0,1) - η (0,1)*Λ (1,0) = 2 * Real.pi * Complex.I * sign) :
    (entry75LatticePeriods Λ η).det ≠ 0 ∧
    ∃ X : Matrix (Fin 2) (Fin 2) ℤ,
      A * entry75LatticePeriods Λ η = entry75LatticePeriods Λ η * X.map (Int.castRingHom ℂ) := by
  constructor
  · have h : (2:ℂ) * Real.pi * Complex.I * sign ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
        (by exact_mod_cast Real.pi_ne_zero)) Complex.I_ne_zero) (by exact_mod_cast hsign)
    rw [entry75LatticePeriods,Matrix.det_fin_two]
    intro hz
    apply h
    rw [← legendre]
    change Λ (1,0) * η (0,1) - Λ (0,1) * η (1,0) = 0 at hz
    linear_combination -hz
  obtain ⟨X,hX,_⟩ := entry75LatticeAction Λ exp hinj exactness (A 0 0) f hf
  have ker (x) := (exactness (Λ x)).mpr ⟨x,rfl⟩
  have desc (x) : exp (A 0 0 * Λ x) = 0 := by rw [hf,ker,map_zero]
  have ex : ∃ y, f y ≠ 0 := by
    by_contra! heq
    exact ne (AddMonoidHom.ext heq)
  obtain ⟨y,hy⟩ := ex
  obtain ⟨z,rfl⟩ := onto y
  have hz : exp z ≠ 0 := fun h => hy (by rw [h,map_zero])
  have ht : exp (A 0 0 * z) ≠ 0 := by rwa [hf]
  have hη (j : Fin 2) := entry75QuasiShift exp Λ η ker _ _ _ desc ζ error hζ he z hz ht
    (if j = 0 then (1,0) else (0,1)) (X 0 j,X 1 j)
    ((hX j).trans (entry75LatticeExpand Λ _ _).symm)
  refine ⟨X,?_⟩
  ext i j
  have h := hη j
  rw [entry75LatticeExpand η] at h
  have h' := hX j
  fin_cases i <;> fin_cases j <;>
    simp [entry75LatticePeriods,Matrix.mul_apply,Fin.sum_univ_two,hol] at h h' ⊢ <;>
    first | linear_combination h' | linear_combination -h

#print axioms entry75ComplexFrame
end Q484.JointCrystal
