import Q484.QuantFull.PureColumnPhase
import Q484.QuantFull.SourceApproxRow

namespace Q484.QuantTheta
open Q484.CompareFull Q484.ChartPhysical Q484.Mixed Q484.Readout Q484.Main Q484.FourierCut
open scoped Classical
open MvPolynomial
noncomputable section
variable {n dim l m N J : ℕ} [NeZero N] {T : Type} [Fintype T] [DecidableEq T]
  (e : Fin dim ≃ Fin n ⊕ T) (ιe : Fin l ≃ Letter (Fin n ⊕ T))
  (w : BoundedFrequency l m) (a : T → ℤ) (z : Fin n ⊕ T → ℂ)
  {F σ : Type} [Field F] (τ : F →+* ℂ) (q : MvPolynomial σ F)
  (gen : (Fin l → ℂ) → σ → ℂ)

theorem pureColumnPhase (x : Fin l → ℂ) :
    pureColumnLinear e ιe w x = pureTorusPhase e ιe w x := by
  exact pureColumnLinear_apply e ιe w x

theorem pureSourceModeError {s : Set (Fin l → ℂ)} {ε : ℝ}
    (he : ∀ t ∈ s, ‖eval (gen t) (MvPolynomial.map τ q) *
      Complex.exp (sourceTorusLinear ιe a z t) * Complex.exp (pureTorusPhase e ιe w t) -
      Complex.exp (sourceModeLinear w t)‖ ≤ ε) :
    ∀ t ∈ s, ‖conjugatePolynomial τ q gen t *
      Complex.exp ((pureColumnLinear e ιe w + sourceTorusLinear ιe a z) t) -
      Complex.exp (sourceModeLinear w t)‖ ≤ ε := by
  intro t ht
  rw [ContinuousLinearMap.add_apply, Complex.exp_add, pureColumnLinear_apply, mul_comm
    (Complex.exp (pureTorusPhase e ιe w t)), ← mul_assoc]
  exact he t ht

theorem sourceTorusFreqBudget :
    (∑ i, |(sourceTorusFreq ιe w i : ℝ)|) ≤ (Fintype.card T : ℝ) * m := by
  calc
    _ ≤ ∑ _i : T, (m : ℝ) := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [sourceTorusFreq, Int.cast_neg, abs_neg]
      have h := w.property (ιe.symm (.inr (.inl (.inr i))))
      have h' : |w.val (ιe.symm (.inr (.inl (.inr i))))| ≤ (m : ℤ) := by
        rw [abs_le]
        constructor <;> omega
      exact_mod_cast h'
    _ = _ := by simp

theorem pureSourceAnalytic (x : Fin l → ℂ)
    (ha : ∀ i, AnalyticAt ℂ (fun y => gen y i) x) :
    AnalyticAt ℂ (conjugatePolynomial τ q gen *
      (fun y => Complex.exp (pureColumnLinear e ιe w y)) *
      (fun y => Complex.exp (sourceTorusLinear ιe a z y))) x := by
  have h (p : MvPolynomial σ ℂ) : AnalyticAt ℂ (fun y => eval (gen y) p) x := by
    induction p using MvPolynomial.induction_on with
    | C c => simp only [eval_C]; exact analyticAt_const
    | add p r hp hr => simp only [map_add]; exact hp.add hr
    | mul_X p i hp => simp only [map_mul, eval_X]; exact hp.mul (ha i)
  exact ((h (MvPolynomial.map τ q)).mul ((pureColumnLinear e ιe w).analyticAt x).cexp).mul
    ((sourceTorusLinear ιe a z).analyticAt x).cexp

theorem pureSourceRow (M : Matrix (Fin l) (Fin l) ℂ) (y : FullGrid (Fin n ⊕ T) N)
    (rows : (Fin l → ℕ) → ℂ) {ρ B ε δ : ℝ}
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections M i‖ ≤ ρ*B)
    (hδ : ε * B^J ≤ δ) :
    let x := fun i => (gridPoint (fullGridEquiv _ N y ∘ ιe) i : ℂ)
    let f := conjugatePolynomial τ q gen * (fun t => Complex.exp (pureColumnLinear e ιe w t)) *
      (fun t => Complex.exp (sourceTorusLinear ιe a z t))
    (∀ t ∈ Metric.closedBall x ρ, ∀ i, AnalyticAt ℂ (fun s => gen s i) t) →
    (∀ t ∈ Metric.closedBall x ρ, ‖eval (gen t) (MvPolynomial.map τ q) *
      Complex.exp (sourceTorusLinear ιe a z t) * Complex.exp (pureTorusPhase e ιe w t) -
      Complex.exp (sourceModeLinear w t)‖ ≤ ε) →
    (∀ k : Fin l → ℕ, (∑ i, k i) < J →
      rows k = holoMultiDeriv (symbolDirections M) k f x / (∏ i, ((k i).factorial : ℂ))) →
    ∀ k : Fin l → ℕ, (∑ i, k i) < J → ‖rows k - mixedMode ιe M w y k‖ ≤ δ := by
  intro x f ha he hj
  refine sourceApproxRow ιe M w y f rows hρ hB hv hδ
    (fun t ht => pureSourceAnalytic e ιe w a z τ q gen t (ha t ht)) ?_ hj
  intro t ht
  simp only [f, Pi.mul_apply, conjugatePolynomial, pureColumnPhase]
  rw [mul_right_comm]
  exact he t ht

end
end Q484.QuantTheta
