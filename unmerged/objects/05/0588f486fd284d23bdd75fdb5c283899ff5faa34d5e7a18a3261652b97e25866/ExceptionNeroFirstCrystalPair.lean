import Q484.Crystal.ExceptionNeroFirstCrystalRing
namespace Q484.Crystal.NeroFirstCopy
open Module MulOpposite Polynomial

/-- In the short model the class of P is represented by P(X)dX/(2Y+a₃).
The pullback fixes Y, so only X and its differential change. -/
theorem firstCrystalPair {K D H : Type} [Field K] [CharZero K]
    [Ring D] [Algebra ℚ D] [AddCommGroup H] [Module K H]
    (b : Basis (Fin 2) K H) (p : Dᵐᵒᵖ →+* Module.End K H)
    (hp : Function.Injective p) (ζ : D) (z : K) (hz : z^2 = -3)
    (cl : K[X] →ₗ[K] H) (h0 : b 0 = cl 1) (h1 : b 1 = cl (-X))
    (pull : let u := (z-1)/2
      ∀ P : K[X], (P=1 ∨ P = -X) → p (op ζ) (cl P) = cl (P.comp (C u * X) * derivative (C u * X))) :
    ∃ ρ : D →ₐ[ℚ] Matrix (Fin 2) (Fin 2) K, Function.Injective ρ ∧
      (∀ d, ρ d = (LinearMap.toMatrix b b (p (op d))).transpose) ∧
      ρ (2*ζ+1) = !![z,0;0,-z] := by
  obtain ⟨ρ,inj,rows⟩ := firstCrystalRing b p hp
  refine ⟨ρ,inj,rows,?_⟩
  let u := (z-1)/2
  have ha : p (op ζ) (b 0) = u • b 0 := by
    rw [h0,pull 1 (Or.inl rfl),← map_smul]
    simp [u, Polynomial.smul_eq_C_mul]
  have hb : p (op ζ) (b 1) = u^2 • b 1 := by
    rw [h1,pull (-X) (Or.inr rfl),← map_smul]
    apply congrArg cl
    simp [u, Polynomial.smul_eq_C_mul]
    <;> ring
  have mat : ρ ζ = !![u,0;0,u^2] := by
    rw [rows]
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [LinearMap.toMatrix_apply,ha,hb,Finsupp.single_apply]
  rw [map_add,map_mul,map_ofNat,map_one,mat]
  have hz0 : 2*u+1=z := by unfold u; ring
  have hz1 : 2*u^2+1= -z := by unfold u; linear_combination hz / 2
  rw [show (2 : Matrix (Fin 2) (Fin 2) K) = 1+1 by norm_num,add_mul,one_mul]
  ext i j
  fin_cases i <;> fin_cases j <;> simp only [Matrix.add_apply] <;> simp [← two_mul,hz0,hz1]

#print axioms firstCrystalPair
end Q484.Crystal.NeroFirstCopy


