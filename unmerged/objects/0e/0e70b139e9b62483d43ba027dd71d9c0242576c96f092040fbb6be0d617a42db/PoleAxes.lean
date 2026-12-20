import Q484.HeightComplex.FactorModeGrid
import Q484.HeightComplex.FactorModeTwist
import Q484.HeightComplex.PrincipalFW
import Q484.HeightFull.TwistValue

namespace Q484.Height
open ComplexFactor Q484.Crystal MarkedProjection
open scoped Matrix
set_option maxHeartbeats 1500000
theorem hpPoleAxis {d : ℕ} {I : Type} {K : I → Type}
    (e : AnalyticIndex K ≃ Fin d) (Ω : Matrix (Fin 2) (Fin 2) ℂ)
    (b : I → Fin 2 → ℂ) (γ : ∀ i, K i → ℂ) (s : Fin d → Bool) (i : I) (r : Fin 2) :
    (periodForms e (analyticMatrix e Ω b γ) s).z i (Pi.single (logIndex e i r) 1) =
      if s (logIndex e i r) then -Ω 0 r else Ω 0 r := by
  change (analyticMatrix e Ω b γ *ᵥ flipLabel s (Pi.single (logIndex e i r) 1)) (logIndex e i 0) = _
  rw [analytic_log]
  fin_cases r <;> simp [Matrix.mulVec,dotProduct,Fin.sum_univ_two,flipLabel,
    Pi.single_apply,logIndex,mul_ite] <;> split_ifs <;> simp_all

theorem hpPoleAxes {d : ℕ} {I : Type} [LinearOrder I]
    (f : Col I (PairIndex I) ≃ Fin d)
    (Λ η : ℤ × ℤ →+ ℂ) (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (P : FW.Periods) (period_eq : ∀ k, Λ k = FW.period P k) :
    let Z := periodForms ((modeColumns I).trans f) (fullPeriods f (twistPeriods Λ η) b γ)
      (columnFlip ∘ f.symm)
    ∀ i, ∃ a c : Fin d, a ≠ c ∧
      ((Z.z i (Pi.single a 1) = P.a ∧ Z.z i (Pi.single c 1) = P.b) ∨
       (Z.z i (Pi.single a 1) = -P.a ∧ Z.z i (Pi.single c 1) = -P.b)) := by
  intro Z i
  let e := (modeColumns I).trans f
  refine ⟨logIndex e i 0, logIndex e i 1, by simp [logIndex], ?_⟩
  unfold Z fullPeriods
  rw [hpPoleAxis,hpPoleAxis]
  rcases i with i | ⟨c,j⟩
  · right
    simp [e,logIndex,modeColumns,columnFlip,twistPeriods,period_eq,FW.period]
  · left
    cases c <;> simp [e,logIndex,modeColumns,columnFlip,twistPeriods,period_eq,FW.period]
#print axioms hpPoleAxes
end Q484.Height

