import Q484.QuantFull.SourceApproxRow

namespace Q484.Height
open Q484.QuantTheta Q484.Mixed Q484.CompareFull Q484.Main Q484.Arch Q484.Smooth Q484.Readout Q484.FourierCut Q484.ChartPhysical
open scoped Classical Matrix
noncomputable section
set_option maxHeartbeats 1800000
variable {d m J N : ℕ} {ρ B ε δ : ℝ}

def hpMode [NeZero N] (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : Fin d → ZMod N) (a : Fin d → ℕ) :=
  realPhase (gridPoint (residuePoint y)) (-w.val) *
    ∏ i, (M *ᵥ (fun j => -(w.val j : ℂ))) i ^ a i / ((a i).factorial : ℂ)

theorem hpModeJet [NeZero N]
    (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : Fin d → ZMod N) (k : Fin d → ℕ) :
    holoMultiDeriv (symbolDirections M) k (fun x => Complex.exp (sourceModeLinear w x))
      (fun i => (gridPoint (residuePoint y) i : ℂ)) /
        (∏ i, ((k i).factorial : ℂ)) = hpMode M w y k := by
  have h (i : Fin d) : sourceModeLinear w (symbolDirections M i) =
      (M *ᵥ (fun j => -(w.val j : ℂ))) i := by
    have h' := congrFun (symbolDirections_mulVec M (-w.val)) i
    rw [complexSymbol_axisFrequency, Finset.mul_sum] at h'
    simp only [Pi.neg_apply, Int.cast_neg] at h'
    rw [← h', sourceModeLinear_apply]
    exact Finset.sum_congr rfl fun j _ => by ring
  have he (x : Fin d → ℝ) : Complex.exp (sourceModeLinear w (fun i => (x i : ℂ))) =
      realPhase x (-w.val) := by
    rw [realPhase_eq_exp, phaseZ, sourceModeLinear_apply]
    congr 1
    simp only [Pi.neg_apply]
    push_cast
    rw [Finset.mul_sum, Finset.sum_mul]
    exact Finset.sum_congr rfl fun j _ => by ring
  have hf : (fun x => Complex.exp (sourceModeLinear w x)) =
      (fun x => 1 * Complex.exp (sourceModeLinear w x)) := by simp
  rw [hf, holoMultiDeriv, torusWordDeriv]
  simp only [List.map_flatten, List.prod_flatten,
    List.map_ofFn, Function.comp_def, List.prod_ofFn, List.map_replicate,
    List.prod_replicate, one_mul, h, he, hpMode, Finset.prod_div_distrib]
  ring

theorem hpApproxRow [NeZero N] (M : Matrix (Fin d) (Fin d) ℂ)
    (w : BoundedFrequency d m) (y : Fin d → ZMod N)
    (f : (Fin d → ℂ) → ℂ) (rows : (Fin d → ℕ) → ℂ)
    (hρ : 0 < ρ) (hB : 1 ≤ B) (hv : ∀ i, (J : ℝ)*‖symbolDirections M i‖ ≤ ρ*B)
    (hδ : ε * B^J ≤ δ) :
    let x := fun i => (gridPoint (residuePoint y) i : ℂ)
    (∀ z ∈ Metric.closedBall x ρ, AnalyticAt ℂ f z) →
    (∀ z ∈ Metric.closedBall x ρ, ‖f z - Complex.exp (sourceModeLinear w z)‖ ≤ ε) →
    (∀ k : Fin d → ℕ, (∑ i, k i) < J →
      rows k = holoMultiDeriv (symbolDirections M) k f x / (∏ i, ((k i).factorial : ℂ))) →
    ∀ k : Fin d → ℕ, (∑ i, k i) < J → ‖rows k - hpMode M w y k‖ ≤ δ := by
  intro x ha he hj k hk
  rw [hj k hk, ← hpModeJet]
  exact (sourceApproxJet (symbolDirections M) k f (fun z => Complex.exp (sourceModeLinear w z))
    x hρ hB hv (fun z hz => ⟨ha z hz, ((sourceModeLinear w).analyticAt z).cexp⟩) he hk).trans hδ

#print axioms hpApproxRow
end
end Q484.Height
