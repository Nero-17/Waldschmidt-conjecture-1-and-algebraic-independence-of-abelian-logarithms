import JPackFlexBasis
namespace Q484.N28
open Q484.Crystal
variable {L K : Type} [Field L] [CharZero L] [NormedField K] [CharZero K]

theorem flex_endpoints (ι : L →+* K) (u a z e : L) (hu : u ≠ 0) :
    ∃ A Z H : Matrix (Fin 2) (Fin 2) L,
      A.det = 1 ∧ Z.det = 1 ∧ H.det = 1 ∧
      A.map ι = flexBasis (ι u) (ι a) ∧ Z.map ι = flexBasis (ι u) (ι z) ∧
      H.map ι = !![1,0;ι e,1] := by
  let R := fun w : L => legendreShiftR w * !![1/u,0;0,u]
  have hd (w : L) : (R w).det = 1 := by
    simp [R,Matrix.det_mul,legendreShiftR,Matrix.det_fin_two,hu]
  have h₂ : ι 2 = 2 := by rw [show (2 : L) = 1+1 by norm_num,map_add,map_one]; norm_num
  have h₃ : ι 3 = 3 := by rw [show (3 : L) = 2+1 by norm_num,map_add,h₂,map_one]; norm_num
  have hmap (w : L) : (R w).map ι = flexBasis (ι u) (ι w) := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [R,flexBasis,legendreShiftR,Matrix.mul_apply,Fin.sum_univ_two,h₂,h₃]
  refine ⟨R a,R z,!![1,0;e,1],hd a,hd z,by simp [Matrix.det_fin_two],hmap a,hmap z,?_⟩
  ext i j
  fin_cases i <;> fin_cases j <;> simp

end Q484.N28
