import Q484.SignedFull.DirectGridTensorBound

namespace Q484.Signed.Direct
open Q484.HeightGrid Q484.Height Q484.Crystal Q484.Readout Q484.Criterion Q484.Tensor MvPolynomial
open Q484.Scales Filter Asymptotics
open scoped Classical
set_option maxHeartbeats 2500000

theorem gridPolyAbsorb (C : ℝ) (a b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ L : ℕ, L ≤ m^a → C*(L:ℝ)^b ≤ (2:ℝ)^m/3 := by
  have h := (isLittleO_pow_const_const_pow_of_one_lt (R:=ℝ) (a*b)
    (by norm_num : (1:ℝ) < 2)).const_mul_left C
  filter_upwards [h.def (by norm_num : (0:ℝ) < 1/3)] with m hm
  intro L hL
  by_cases hc : 0 ≤ C
  · have hL' : (L:ℝ) ≤ (m:ℝ)^a := by exact_mod_cast hL
    rw [Real.norm_eq_abs, Real.norm_eq_abs,abs_of_nonneg (by positivity),
      abs_of_nonneg (by positivity)] at hm
    calc
      _ ≤ C*((m:ℝ)^a)^b := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hL' _) hc
      _ = C*(m:ℝ)^(a*b) := by rw [pow_mul]
      _ ≤ _ := by linarith
  · exact (mul_nonpos_of_nonpos_of_nonneg (le_of_not_ge hc) (by positivity)).trans (by positivity)

variable {I J : Type} [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)]

theorem gridTensorAbsorb (row col : J → I) (r : ℕ) (U : Matrix (Fin 2) (Fin 2) ℂ)
    (f : MvPolynomial (MarkIndex I J) ℚ) (a : MarkIndex I J → ℤ) (b : ℕ) :
    ∀ᶠ m : ℕ in atTop, ∀ (L : ℕ), 1 ≤ L → L ≤ m^b →
      ∀ i : MarkParam I J → Fin L, ‖gridTensor row col r U f a (some i)‖ + 1 ≤ (2:ℝ)^m := by
  obtain ⟨c,hc⟩ := (Set.finite_range (fun p : Fin 2 × Fin 2 => ‖U p.1 p.2‖)).bddAbove
  let C := max 1 (max c ‖U.det‖)
  have hC : 1 ≤ C := le_max_left _ _
  have hd : ‖U.det‖ ≤ C := (le_max_right _ _).trans (le_max_right _ _)
  have hU : ∀ i j, ‖U i j‖ ≤ C := fun i j =>
    (hc (Set.mem_range_self (i,j))).trans ((le_max_left _ _).trans (le_max_right _ _))
  let g := MvPolynomial.map (algebraMap ℚ ℂ) f
  let A := nodeMass (AlgHom.id ℚ ℂ) 1 g / ‖aeval (fun j => (a j : ℂ)) f‖ *
    ‖markedSample r U (fun j => (a j : ℂ))‖
  filter_upwards [gridPolyAbsorb ((2*C)^(2*r)) b (2*r),gridPolyAbsorb A b g.totalDegree,
    gridPolyAbsorb 1 b 0] with m h₁ h₂ h₃
  intro L hl hL i
  have h₀ : 1 ≤ (2:ℝ)^m/3 := by simpa using h₃ L hL
  have h := gridTensorBound row col r U f a hC hU hd hl i
  rw [mul_pow] at h
  have hA := h₂ L hL
  unfold A g at hA
  refine (add_le_add_left h 1).trans ?_
  have ha : nodeMass (AlgHom.id ℚ ℂ) 1 g * (L:ℝ)^g.totalDegree /
      ‖aeval (fun j => (a j : ℂ)) f‖ * ‖markedSample r U (fun j => (a j : ℂ))‖ ≤ (2:ℝ)^m/3 := by
    convert hA using 1
    unfold g
    ring
  exact (add_le_add (add_le_add (h₁ L hL) ha) h₀).trans (by linarith)

#print axioms gridTensorAbsorb
end Q484.Signed.Direct
