import ABN48Lower
import Q484.Curve.IndexTrace
import Q484.Curve.TraceRankDifferenceN7
import Q484.Curve.ClassNumber
namespace Q484.Curve
namespace N48Arithmetic
open Module NumberField
noncomputable section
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

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem n48Integral :
    NumberField.discr DescentField = 3017 ∧
    Submodule.span ℤ (Set.range (fun i : Fin 5 => integralTheta ^ i.val)) = ⊤ ∧
    Prime (2 : DescentIntegers) ∧ NumberField.classNumber DescentField = 1 ∧
    (4 / Real.pi)^2 * ((Nat.factorial 5 : ℝ) / 5^5 * Real.sqrt 3017) < 3.42 := by
  have h1 := powerTraceOne
  have h2 := powerTraceTwo
  have h3 := powerTraceThree
  have h4 := powerTraceFour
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
  let b := Module.finBasisOfFinrankEq ℤ DescentIntegers rank
  have hdet : (b.toMatrix v).det ^ 2 * NumberField.discr DescentField = 3017 := by
    have hh := hv
    rw [← b.toMatrix_map_vecMul v, Algebra.discr_of_matrix_vecMul, NumberField.discr_eq_discr DescentField b] at hh
    exact hh
  have sq : Squarefree (3017 : ℤ) := by
    apply Int.squarefree_natAbs.mp
    change Squarefree (3017 : ℕ)
    decide +kernel
  have unit : IsUnit (b.toMatrix v).det := by
    apply sq
    rw [← pow_two, ← hdet]
    exact dvd_mul_right _ _
  have hs : (b.toMatrix v).det ^ 2 = 1 := by
    rcases Int.isUnit_iff.mp unit with h | h <;> rw [h] <;> norm_num
  rw [hs, one_mul] at hdet
  have hu : IsUnit (b.det v) := by
    rw [Module.Basis.det_apply]
    exact unit
  refine ⟨hdet, (b.is_basis_iff_det.mpr hu).2,
    descentPrimeTwo, descentClassNumber, ?_⟩
  have hp : 4 / Real.pi ≤ (4 / 3.1415 : ℝ) :=
    div_le_div_of_nonneg_left (by norm_num) (by norm_num) Real.pi_gt_d4.le
  have hr : Real.sqrt 3017 ≤ 54.93 := by
    apply (Real.sqrt_le_iff).mpr
    norm_num
  calc
    _ ≤ (4 / 3.1415 : ℝ)^2 * ((Nat.factorial 5 : ℝ) / 5^5 * 54.93) := by gcongr
    _ < _ := by norm_num [Nat.factorial]
end
end N48Arithmetic
noncomputable section
open scoped Classical
open Module
set_option maxHeartbeats 600000 in
theorem n48ActualProjection [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]] :
    let hd : finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
    letI : FiniteDimensional ℚ_[2] DescentCompletion := FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
    letI : IsGalois ℚ_[2] DescentCompletion := descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
    let P := onModTwo (descentPointMap (algebraMap DescentField DescentCompletion)) (QuotientAddGroup.mk ellipticSecond)
    P ∈ LinearMap.ker (onModTwo (localPointTrace hd)) ∧ kummerFirstModTwo DescentCompletion P ≠ 0 := by
  have hd : finrank ℚ_[2] DescentCompletion = 5 := descentLocalDegree
  letI : FiniteDimensional ℚ_[2] DescentCompletion :=
    FiniteDimensional.of_finrank_pos (by rw [hd]; decide)
  letI : IsGalois ℚ_[2] DescentCompletion :=
    descentCompletionGaloisOfReduction localReduction localReductionSurjective hd
  let ι := algebraMap DescentField DescentCompletion
  have root : (ι descentTheta)^5 = (ι descentTheta)^3 + 1 := by
    simpa using congrArg ι descentThetaRelation
  obtain ⟨σ,ho,dist,_⟩ := localTwoFiveRoots hd root
  have pow (n : ℕ) (a : DescentCompletion) : σ.toRingEquiv.toRingHom^[n] a = (σ ^ n) a := by
    induction n with
    | zero => rw [pow_zero]; rfl
    | succ n ih =>
      rw [Function.iterate_succ_apply',ih,pow_succ']
      rfl
  have distinct : Function.Injective
      (fun j : Fin 5 => σ.toRingEquiv.toRingHom^[j.val] (ι descentTheta)) := by
    simpa only [pow] using dist
  exact n48Projection ι σ.toRingEquiv.toRingHom distinct
    (Ideal.Quotient.mk _) localFromFour descentResidueFintypeCard
    Ideal.Quotient.mk_surjective
    (fun x => Ideal.Quotient.eq_zero_iff_mem.trans Ideal.mem_span_singleton)
    localReductionZero (by norm_num) (algebraMap DescentIntegers DescentLocalIntegers integralTheta)
    (by simpa using congrArg (algebraMap DescentIntegers DescentLocalIntegers) integralThetaRelation)
    rfl (localPointTrace hd) (descentPointMap (algebraMap ℚ_[2] DescentCompletion))
    (localPointTrace_degree hd) (localPointTrace_sum hd σ ho)

local notation "G" => WeierstrassCurve.Affine.Point (descentCurve DescentField)
local notation "B" => WeierstrassCurve.Affine.Point (descentCurve ℚ)
local notation "L" => WeierstrassCurve.Affine.Point (descentCurve DescentCompletion)
local notation "C" => WeierstrassCurve.Affine.Point (descentCurve ℚ_[2])

set_option maxHeartbeats 600000 in
theorem n48UpperOfLocalIndices
    [DecidableEq DescentField] [DecidableEq DescentCompletion] [DecidableEq ℚ_[2]]
    [Module.Finite ℤ G]
    (l : (Fin 5 → ℤ_[2]) →+ L) (il : Function.Injective l)
    (fl : traceIndexFinite (X := Fin 5 → ℤ_[2]) (Y := L) l)
    (c : (Fin 1 → ℤ_[2]) →+ C) (ic : Function.Injective c)
    (fc : traceIndexFinite (X := Fin 1 → ℤ_[2]) (Y := C) c) :
    pointKernelRank (X := G) (Y := B) globalPointTrace ≤ 2 := by
  letI : Module.Finite ℤ B := rationalPointFiniteOfDescentN7
  exact (index_trace_rank l il fl c ic fc).2.le

end
end Q484.Curve
