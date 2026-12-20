import Q484.Crystal.ExceptionTwoSwapN6
import Q484.Crystal.ExceptionTwoNormalizeN6
import Q484.Crystal.ExceptionTwoWordsN6

namespace Q484.Crystal
local notation "M₂" => Matrix (Fin 2) (Fin 2)
theorem exceptionTwoReferenceN6 {K D : Type} [Field K] [CharZero K] [IsAlgClosed K]
    [Ring D] [Algebra ℚ D] (A : D →ₐ[ℚ] M₂ K) (d j : D)
    (square : j * j = -1) (anti : j * d = (-d) * j)
    (z : K) (hne : z ≠ -z) (diag : A d = !![z,0;0,-z]) :
    ∃ a : K, a ≠ 0 ∧ A j = !![0,a^2;-(a^2)⁻¹,0] ∧
      ∀ (N : D →ₐ[ℚ] M₂ K) (B : M₂ K), B.det = 1 →
      (∀ x, B * N x = A x * B) →
      let X := !![a⁻¹,0;0,a] * B
      X.det = 1 ∧ ∀ l : List Bool, X * N (l.map (fun t => if t then j else d)).prod =
        (l.map (fun t => if t then !![(0:K),1;-1,0] else !![z,0;0,-z])).prod * X := by
  have sq : A j * A j = -1 := by rw [← map_mul, square, map_neg, map_one]
  have hs : A j * !![z,0;0,-z] = !![-z,0;0,z] * A j := by
    have eq : - (!![z,0;0,-z] : M₂ K) = !![-z,0;0,z] := by
      ext i r
      fin_cases i <;> fin_cases r <;> simp
    rw [← diag, ← map_mul, anti, map_mul, map_neg, diag, eq]
  obtain ⟨c,hc,hJ⟩ := exceptionTwoSwapN6 hne (A j) hs sq
  obtain ⟨a,ha⟩ := IsAlgClosed.exists_pow_nat_eq c (by decide : 0 < (2 : ℕ))
  have hn : a ≠ 0 := fun h => hc (by rw [← ha,h]; norm_num)
  refine ⟨a,hn,by rw [ha,hJ],?_⟩
  intro N B hd inter
  obtain ⟨det,hx,hy⟩ := exceptionTwoNormalizeN6 B (N d) (N j) a c z (-z) hd hn ha.symm
    ((inter d).trans (by rw [diag])) ((inter j).trans (by rw [hJ]))
  exact ⟨det,exceptionTwoWordsN6 N (!![a⁻¹,0;0,a] * B) d j hx hy⟩

#print axioms exceptionTwoReferenceN6
end Q484.Crystal
