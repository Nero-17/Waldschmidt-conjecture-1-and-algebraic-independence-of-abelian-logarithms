import Q484.Tensor.AssignedEndpoints

namespace Q484.Tensor
open Q484.Spectral Q484.Upper Q484.Criterion Polynomial
open scoped Matrix.Norms.Operator

/-- The endpoint and scalar entries all use the predetermined digit map.
The scalar absorbs exactly the radix shift of the repeated chain. -/
theorem u29FixedEndpointWeights {s d : ℕ} {State : Type}
    [Fintype State] [DecidableEq State]
    (L : Matrix (EndIndex s d) State ℂ) (R : Matrix State (EndIndex s d) ℂ)
    (w : ℂ) (b k t : ℕ) (F : ℂ → GaussianInt[X]) (hz : F 0 = 0)
    (hF : ∀ z : ℂ, ‖z‖ ≤ 2^k →
      (F z).natDegree ≤ b+k+1 ∧ gaussianMass (F z) ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
      ‖z - gaussianEval gaussianPlus b 2 (F z)‖ ≤ 1/2^b)
    (hl : ∀ i j, ‖L i j‖ ≤ 2^k) (hr : ∀ i j, ‖R i j‖ ≤ 2^k)
    (hw : ‖w‖ ≤ 2^k) :
    let L' := L.map F
    let R' := R.map F
    let q := F w
    let shift := t*(b+s*(b+b)+b)
    let N := shift+b
    entryDegreeLE L' (b+k+1) ∧ entryDegreeLE R' (b+k+1) ∧
    (∀ i j, gaussianMass (L' i j) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
    (∀ i j, gaussianMass (R' i j) ≤ 2*((b+k+1 : ℕ) : ℝ)) ∧
    (∀ x : Entry s d,
      ‖assignedLeft L x‖ ≤ Fintype.card State * ((2:ℝ)^k + 1/2^b) ∧
      ‖assignedCol R' b x‖ ≤ (2:ℝ)^k + 1/2^b ∧
      (∀ i j, ‖assignedLeft L x i j - assignedRow L' b x i j‖ ≤ 1/2^b) ∧
      (∀ i j, ‖assignedRight R x i j - assignedCol R' b x i j‖ ≤ 1/2^b)) ∧
    ‖w - gaussianEval gaussianPlus N 2 q * (2:ℂ)^shift‖ ≤ 1/2^b ∧
    q.natDegree ≤ b+k+1 ∧ gaussianMass q ≤ 2*((b+k+1 : ℕ) : ℝ) ∧
    (w = 0 → q = 0) := by
  intro L' R' q shift N
  have left (i j) := hF _ (hl i j)
  have right (i j) := hF _ (hr i j)
  obtain ⟨degree,mass,err⟩ := hF w hw
  refine ⟨fun i j => (left i j).1, fun i j => (right i j).1,
    fun i j => (left i j).2.1, fun i j => (right i j).2.1, ?_, ?_,
    degree, mass, fun h => (congrArg F h).trans hz⟩
  · intro x
    have colErr (i j) : ‖assignedRight R x i j - assignedCol R' b x i j‖ ≤ 1/2^b :=
      (right i (x.1 1,x.2 0)).2.2
    refine ⟨?_, ?_, fun _ j => (left (x.1 2,x.2 1) j).2.2, colErr⟩
    · have h (i j) : ‖assignedLeft L x i j - (0 : Matrix Unit State ℂ) i j‖ ≤
          (2:ℝ)^k + 1/2^b := by
        rw [Matrix.zero_apply, sub_zero]
        exact (hl (x.1 2,x.2 1) j).trans (le_add_of_nonneg_right (by positivity))
      simpa only [sub_zero] using entry_op_error (assignedLeft L x) 0
        ((2:ℝ)^k + 1/2^b) (by positivity) h
    · have h (i j) : ‖assignedCol R' b x i j - (0 : Matrix State Unit ℂ) i j‖ ≤
          (2:ℝ)^k + 1/2^b := by
        rw [Matrix.zero_apply, sub_zero]
        have ht := norm_add_le (assignedRight R x i j)
          (assignedCol R' b x i j - assignedRight R x i j)
        rw [add_sub_cancel, norm_sub_rev] at ht
        exact ht.trans (add_le_add (hr i (x.1 1,x.2 0)) (colErr i j))
      simpa using entry_op_error (assignedCol R' b x) 0
        ((2:ℝ)^k + 1/2^b) (by positivity) h
  · have hpow : (2:ℂ)^N = 2^b * 2^shift := by
      rw [← pow_add, Nat.add_comm b shift]
    have heval : gaussianEval gaussianPlus N 2 q * (2:ℂ)^shift =
        gaussianEval gaussianPlus b 2 q := by
      simp only [gaussianEval, zpow_neg, zpow_natCast, hpow]
      field_simp
    rw [heval]
    exact err

#print axioms u29FixedEndpointWeights
end Q484.Tensor
