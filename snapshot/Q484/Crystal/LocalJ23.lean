import Q484.Crystal.ExceptionNeroFirstQuotientAction

namespace Q484.Crystal.NeroFirstCopy
open Q484.CrystalFull Q484.JointCrystal

theorem localJ23 {K D : Type} [Field K] [CharZero K] [Ring D] [Algebra ℚ D]
    (S : Subfield K) (ρ : D →ₐ[ℚ] Frame K) (d j : D) (w a : K)
    (hD : ρ d = !![w,0;0,-w]) (hJ : ρ j = !![0,a^2;-(a^2)⁻¹,0])
    (hw : w ∈ S) (ha : a^2 ∈ S) (i : Fin 4) (r s : Fin 2) :
    ρ (firstQuotientArrow d j i) r s ∈ S := by
  have hd : ∀ u v, ρ d u v ∈ S := by
    intro u v
    rw [hD]
    fin_cases u <;> fin_cases v <;> simp [hw]
  have hj : ∀ u v, ρ j u v ∈ S := by
    intro u v
    rw [hJ]
    fin_cases u <;> fin_cases v <;> simp [ha, S.neg_mem (S.inv_mem ha)]
  have nat (n : ℕ) (u v : Fin 2) : ρ (n : D) u v ∈ S := by
    rw [map_natCast, Matrix.natCast_apply]
    split <;> simp
  have prod (x y : D) (hx : ∀ u v, ρ x u v ∈ S) (hy : ∀ u v, ρ y u v ∈ S)
      (u v : Fin 2) : ρ (x*y) u v ∈ S := by
    rw [map_mul, Matrix.mul_apply, Fin.sum_univ_two]
    exact S.add_mem (S.mul_mem (hx _ _) (hy _ _)) (S.mul_mem (hx _ _) (hy _ _))
  have three : ∀ u v, ρ (3 : D) u v ∈ S := by simpa using nat 3
  have four : ρ (4 : D) r s ∈ S := by simpa using nat 4 r s
  have thirteen : ρ (13 : D) r s ∈ S := by simpa using nat 13 r s
  fin_cases i
  · change ρ (-4+3*j) r s ∈ S
    rw [map_add, Matrix.add_apply, map_neg, Matrix.neg_apply]
    exact S.add_mem (S.neg_mem four) (prod 3 j three hj r s)
  · change ρ (1 : D) r s ∈ S
    simpa using nat 1 r s
  · change ρ (-4-3*j) r s ∈ S
    rw [map_sub, Matrix.sub_apply, map_neg, Matrix.neg_apply]
    exact S.sub_mem (S.neg_mem four) (prod 3 j three hj r s)
  · change ρ (-13+3*(d*j)) r s ∈ S
    rw [map_add, Matrix.add_apply, map_neg, Matrix.neg_apply]
    exact S.add_mem (S.neg_mem thirteen) (prod 3 (d*j) three (prod d j hd hj) r s)

#print axioms localJ23
end Q484.Crystal.NeroFirstCopy
