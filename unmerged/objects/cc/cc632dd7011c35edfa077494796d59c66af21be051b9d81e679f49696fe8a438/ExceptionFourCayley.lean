import Q484.CrystalFull.ManyCharts
namespace Q484.Crystal
open Q484.CrystalFull
noncomputable section
variable {K : Type}

def fourCayleyDen [CommRing K] (u : Fin 3 → K) : K :=
  1 + 3 * u 0 ^ 2 + u 1 ^ 2 + 3 * u 2 ^ 2

def fourCayleyNum [CommRing K] (s : K) (u : Fin 3 → K) : Frame K :=
  !![2 - fourCayleyDen u + 2*s*u 0, 2*(u 1+s*u 2);
    2*(-u 1+s*u 2), 2 - fourCayleyDen u - 2*s*u 0]

variable [Field K] [CharZero K]
def fourCayley (s : K) (u : Fin 3 → K) : Frame K :=
  Matrix.of fun i j => fourCayleyNum s u i j / fourCayleyDen u

theorem fourCayley_det (s : K) (hs : s^2 = -3) (u : Fin 3 → K)
    (hd : fourCayleyDen u ≠ 0) : (fourCayley s u).det = 1 := by
  simp only [Matrix.det_fin_two, fourCayley, Matrix.of_apply, div_mul_div_comm,
    ← sub_div, div_eq_iff (mul_ne_zero hd hd)]
  simp [fourCayleyNum, fourCayleyDen]
  linear_combination -4 * (u 0 ^ 2 + u 2 ^ 2) * hs

theorem fourCayley_inverse (s : K) (hs : s^2 = -3) (M : Frame K)
    (hm : M.det = 1) (ht : 2 + M 0 0 + M 1 1 ≠ 0) :
    ∃ u : Fin 3 → K, fourCayleyDen u ≠ 0 ∧ fourCayley s u = M := by
  let t := 2 + M 0 0 + M 1 1
  let u : Fin 3 → K := ![(M 0 0-M 1 1)/(s*t), (M 0 1-M 1 0)/t,
    (M 0 1+M 1 0)/(s*t)]
  have sn : s ≠ 0 := by intro h; rw [h] at hs; norm_num at hs
  have tn : t ≠ 0 := ht
  have he : fourCayleyDen u = 4/t := by
    rw [Matrix.det_fin_two] at hm
    simp [fourCayleyDen,u,div_pow, mul_pow, hs]
    field_simp
    dsimp [t]
    linear_combination 4 * hm
  have hd : fourCayleyDen u ≠ 0 := by rw [he]; exact div_ne_zero (by norm_num) tn
  refine ⟨u,hd,?_⟩
  ext i j
  rw [fourCayley,Matrix.of_apply,div_eq_iff hd]
  fin_cases i <;> fin_cases j <;> simp only [fourCayleyNum,he] <;> simp [u] <;>
    field_simp <;> try ring_nf
  all_goals dsimp [t] <;> ring

#print axioms fourCayley_det
#print axioms fourCayley_inverse
end
end Q484.Crystal

