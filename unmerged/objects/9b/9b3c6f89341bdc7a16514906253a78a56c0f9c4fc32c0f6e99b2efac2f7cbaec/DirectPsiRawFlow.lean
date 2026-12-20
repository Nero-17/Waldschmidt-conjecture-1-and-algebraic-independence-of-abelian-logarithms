import Q484.SignedFull.DirectPsiRawArch
import Q484.Readout.FlowRadius
import Q484.Readout.RowFlowValue

namespace Q484.Signed.Direct
open Q484.Local Q484.Smooth Q484.Readout MvPolynomial
variable {K F R V : Type} [Field K] [Field F] [CommRing R] [Algebra K R] [Algebra K F]
    [Fintype V] {d b D₀ J : ℕ} {M A H : ℝ}
set_option maxHeartbeats 2000000

noncomputable def psiRawSlope (d v b : ℕ) (M A : ℝ) :=
  Real.log (1 + v*M*((b:ℝ)+1)*d) + b*A

theorem psiRawSlope_nonneg (d v b : ℕ) (hm : 0 ≤ M) (ha : 0 ≤ A) :
    0 ≤ psiRawSlope d v b M A :=
  add_nonneg (Real.log_nonneg (le_add_of_nonneg_right (by positivity))) (by positivity)

variable (x : V → R) (D : Fin d → Derivation K R R) (W : Fin d → V → MvPolynomial V K)
    (hw : ∀ i j, aeval x (W i j) = D i (x j))
    (ev : R →+* F) (he : ∀ z : K, ev (algebraMap K R z) = algebraMap K F z)
    (σ : F →+* ℂ) (hm : 0 ≤ M)
    (hW : ∀ i j, simplexMass (MvPolynomial.map (σ.comp (algebraMap K F)) (W i j)) ≤ M)
    (hb : ∀ i j, (W i j).totalDegree ≤ b)
    (ha : 0 ≤ A) (hx : ∀ i, ‖σ (ev (x i))‖ ≤ Real.exp A)
include hw he hm hW hb ha hx

theorem directPsiRawFlow (j : V) (k : Fin d → ℕ) :
    ‖σ (algebraicJet (fun i => D i) ev (x j) k)‖ ≤
      Real.exp (A + psiRawSlope d (Fintype.card V) b M A * (∑ i,k i : ℕ)) := by
  let B := (Fintype.card V : ℝ) * M * ((b:ℝ)+1)
  have hB : 0 ≤ B := by unfold B; positivity
  have hA := Real.one_le_exp_iff.mpr ha
  refine (rowFlowValue (a:=b) σ (fun i => D i) ev (x j) hA hB ?_ k).trans ?_
  · intro n u
    let p := wordDeriv (fun i q => ∑ l, W i l * pderiv l q) u (X j)
    obtain ⟨hdeg,hmass⟩ := flowMass_word (σ.comp (algebraMap K F)) W hm hW hb j u
    have heq : wordDeriv (fun i => D i) u (x j) = aeval x p := by
      simpa only [aeval_X] using flowLift_word x D W (fun i l => (hw i l).symm) u (X j)
    rw [heq, flowEval ev he σ x p, Nat.mul_comm b n]
    refine rowFlowPolynomial _ _ hA hx ?_ hmass
    unfold totalDegree
    rw [support_map_of_injective p (σ.comp (algebraMap K F)).injective]
    exact hdeg
  · rw [Real.exp_add, mul_comm (psiRawSlope _ _ _ _ _), Real.exp_nat_mul]
    apply mul_le_mul_of_nonneg_left _ (Real.exp_pos _).le
    apply pow_le_pow_left₀ (by positivity)
    change B * Real.exp A ^ b * d ≤ Real.exp (Real.log (1 + B * d) + b * A)
    rw [Real.exp_add, Real.exp_log (by positivity), Real.exp_nat_mul]
    rw [mul_right_comm B]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (by positivity)

theorem directPsiRawFlowLetter (p : MvPolynomial V F)
    (hd : p.totalDegree ≤ D₀) (hp : simplexMass (MvPolynomial.map σ p) ≤ Real.exp H)
    (k : Fin d → ℕ) (hk : (∑ t,k t) ≤ J) :
    ‖σ (letterCoeff p (fun j => algebraicJet (fun i => D i) ev (x j)) k)‖ ≤
      Real.exp (psiRawArchPrice d D₀ J H A (psiRawSlope d (Fintype.card V) b M A)) :=
  directPsiRawArch σ p _ ha (psiRawSlope_nonneg _ _ _ hm ha) hd hp
    (fun j t _ => directPsiRawFlow x D W hw ev he σ hm hW hb ha hx j t) k hk

#print axioms directPsiRawFlow
#print axioms directPsiRawFlowLetter
end Q484.Signed.Direct
