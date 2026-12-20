import Q484.Curve.ClassNumber

namespace Q484.Curve.Five
open NumberField NumberField.InfinitePlace Module Matrix
open scoped Real

private def moment : ℕ → ℤ
  | 0 => 5
  | 2 => 2
  | 4 => 2
  | 5 => 5
  | 6 => 2
  | 7 => 7
  | 8 => 2
  | _ => 0

private def quinticGram : Matrix (Fin 5) (Fin 5) ℤ :=
  Matrix.of fun i j => moment (i.val + j.val)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 800000 in
private theorem quinticGramDet : quinticGram.det = 3017 := by
  rw [Matrix.det_succ_row_zero, Fin.sum_univ_five]
  simp only [Matrix.det_succ_row_zero (n := 3), Fin.sum_univ_four, Matrix.det_fin_three,
    Matrix.submatrix_apply, quinticGram, Matrix.of_apply]
  decide +kernel

private theorem gramValue
    (h1 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 1) = 0)
    (h2 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 2) = 2)
    (h3 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 3) = 0)
    (h4 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 4) = 2) :
    Algebra.discr ℤ (fun i : Fin 5 => integralTheta ^ i.val) = 3017 := by
  have rank : finrank ℤ DescentIntegers = 5 :=
    (NumberField.RingOfIntegers.rank DescentField).trans descentFieldDegree
  have h0 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 0) = 5 := by
    rw [pow_zero, ← map_one (algebraMap ℤ DescentIntegers), Algebra.trace_algebraMap, rank]
    norm_num
  have recu (n : ℕ) : Algebra.trace ℤ DescentIntegers (integralTheta ^ (5+n)) =
      Algebra.trace ℤ DescentIntegers (integralTheta ^ (3+n)) +
      Algebra.trace ℤ DescentIntegers (integralTheta ^ n) := by
    rw [pow_add, integralThetaRelation, add_mul, one_mul, ← pow_add, map_add]
  have h5 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 5) = 5 := by
    rw [show 5 = 5+0 from rfl, recu, h0, show 3+0 = 3 from rfl, h3]; norm_num
  have h6 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 6) = 2 := by
    rw [show 6 = 5+1 from rfl, recu, h1, show 3+1 = 4 from rfl, h4]; norm_num
  have h7 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 7) = 7 := by
    rw [show 7 = 5+2 from rfl, recu, h2, show 3+2 = 5 from rfl, h5]; norm_num
  have h8 : Algebra.trace ℤ DescentIntegers (integralTheta ^ 8) = 2 := by
    rw [show 8 = 5+3 from rfl, recu, h3, show 3+3 = 6 from rfl, h6]; norm_num
  have hm (n : ℕ) (hn : n ≤ 8) :
      Algebra.trace ℤ DescentIntegers (integralTheta ^ n) = moment n := by
    interval_cases n
    · exact h0
    · exact h1
    · exact h2
    · exact h3
    · exact h4
    · exact h5
    · exact h6
    · exact h7
    · exact h8
  let v : Fin 5 → DescentIntegers := fun i => integralTheta ^ i.val
  have he : Algebra.traceMatrix ℤ v = quinticGram := by
    ext i j
    rw [Algebra.traceMatrix_apply, Algebra.traceForm_apply]
    change Algebra.trace ℤ DescentIntegers (integralTheta ^ i.val * integralTheta ^ j.val) =
      moment (i.val + j.val)
    rw [← pow_add]
    exact hm _ (by omega)
  have hv : Algebra.discr ℤ v = 3017 := by
    rw [Algebra.discr_def, he, quinticGramDet]
  exact hv

private theorem square_factor (d : ℤ) (h : d ^ 2 ∣ 3017) : d ^ 2 = 1 := by
  have hd : d ^ 2 ≤ 3017 := Int.le_of_dvd (by norm_num) h
  have hr : d.natAbs < 55 := by
    have : -55 < d ∧ d < 55 := by
      constructor
      · by_contra! hneg
        nlinarith [mul_nonneg_of_nonpos_of_nonpos (show d + 55 ≤ 0 by omega) (show d - 55 ≤ 0 by omega)]
      · by_contra! hpos
        nlinarith [mul_nonneg (show 0 ≤ d - 55 by omega) (show 0 ≤ d + 55 by omega)]
    omega
  have test : ∀ i : Fin 55, (i.val : ℤ)^2 ∣ 3017 → (i.val : ℤ)^2 = 1 := by
    decide +kernel
  have e : (d.natAbs : ℤ)^2 = d^2 := by rw [Int.natCast_natAbs, sq_abs]
  rw [← e] at h ⊢
  exact test ⟨_, hr⟩ h

theorem discriminant_and_order :
    discr DescentField = 3017 ∧
    Algebra.adjoin ℤ ({integralTheta} : Set DescentIntegers) = ⊤ := by
  have rank : finrank ℤ DescentIntegers = 5 :=
    (NumberField.RingOfIntegers.rank DescentField).trans descentFieldDegree
  let b := Module.finBasisOfFinrankEq ℤ DescentIntegers rank
  let v : Fin 5 → DescentIntegers := fun i => integralTheta ^ i.val
  have hv : Algebra.discr ℤ v = 3017 :=
    gramValue powerTraceOne powerTraceTwo powerTraceThree powerTraceFour
  have he : (b.toMatrix v).det ^ 2 * NumberField.discr DescentField = 3017 := by
    conv_rhs => rw [← hv, ← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul,
      NumberField.discr_eq_discr DescentField b]
  have hu := square_factor (b.toMatrix v).det ⟨_, he.symm⟩
  rw [hu, one_mul] at he
  have hunit : IsUnit (b.toMatrix v).det := by
    rw [Int.isUnit_iff, ← sq_eq_one_iff]
    exact hu
  let f := algebraMap ℤ DescentIntegers
  have hm : (b.toMatrix v).map f * ((b.toMatrix v)⁻¹).map f = 1 := by
    change f.mapMatrix (b.toMatrix v) * f.mapMatrix ((b.toMatrix v)⁻¹) = 1
    rw [← map_mul, Matrix.mul_nonsing_inv _ hunit, map_one]
  have hb : v ᵥ* ((b.toMatrix v)⁻¹).map f = ⇑b := by
    calc
      _ = (⇑b ᵥ* (b.toMatrix v).map f) ᵥ* ((b.toMatrix v)⁻¹).map f := by
        rw [show ⇑b ᵥ* (b.toMatrix v).map f = v from b.toMatrix_map_vecMul v]
      _ = _ := by rw [Matrix.vecMul_vecMul, hm, Matrix.vecMul_one]
  let S := Algebra.adjoin ℤ ({integralTheta} : Set DescentIntegers)
  have ht : integralTheta ∈ S := Algebra.subset_adjoin (Set.mem_singleton _)
  have hbase (i : Fin 5) : b i ∈ S := by
    rw [← show (v ᵥ* ((b.toMatrix v)⁻¹).map f) i = b i from congrFun hb i]
    change (∑ j, v j * f ((b.toMatrix v)⁻¹ j i)) ∈ S
    exact S.sum_mem fun j _ => S.mul_mem (S.pow_mem ht _) (S.algebraMap_mem _)
  refine ⟨he, eq_top_iff.mpr ?_⟩
  intro x _
  change x ∈ S
  rw [← b.sum_repr x]
  exact S.sum_mem fun i _ => S.smul_mem (hbase i) _

theorem minkowski_strict :
    (4 / Real.pi) ^ 2 * ((Nat.factorial 5 : ℝ) / (5 : ℝ)^5 *
      Real.sqrt |(NumberField.discr DescentField : ℝ)|) < 3.42 := by
  rw [discriminant_and_order.1]
  have hs : Real.sqrt |((3017 : ℤ) : ℝ)| ≤ 54.93 := by
    rw [Real.sqrt_le_iff]
    norm_num
  have hp : 4 / Real.pi ≤ (4 / 3.1415 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d4.le
  calc
    _ ≤ (4 / 3.1415 : ℝ)^2 * ((Nat.factorial 5 : ℝ) / (5 : ℝ)^5 * 54.93) :=
      mul_le_mul (pow_le_pow_left₀ (by positivity) hp _)
        (mul_le_mul_of_nonneg_left hs (by positivity)) (by positivity) (by positivity)
    _ < 3.42 := by norm_num [Nat.factorial]

end Q484.Curve.Five

