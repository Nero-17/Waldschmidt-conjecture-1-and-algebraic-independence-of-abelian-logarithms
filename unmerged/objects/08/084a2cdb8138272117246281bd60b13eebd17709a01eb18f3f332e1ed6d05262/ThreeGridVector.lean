import Q484.Crystal.TracePeriodPrimitive
import Q484.Crystal.TracePeriodPair
import Q484.HeightComplex.TaylorProjection
import Q484.MixedSlots.ThreeGridExpansion
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.Height Filter Topology MvPolynomial
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency true
variable {d : ℕ}
variable (pp : Fin 3 → PeriodPair)
  (z w : Fin 3 → (Fin d → ℂ) →ₗ[ℂ] ℂ)

def threeGridVector (v : Fin d → ℂ) (j : Fin 3 × Fin 3) : ℂ :=
  ![w j.1 v - tracePeriodZeta (pp j.1) (z j.1 v),
    ℘[pp j.1] (z j.1 v), ℘'[pp j.1] (z j.1 v)] j.2

theorem threeGridVectorAnalytic (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice) (j : Fin 3 × Fin 3) :
    AnalyticAt ℂ (fun v => threeGridVector pp z w v j) c := by
  obtain ⟨i,b⟩ := j
  have hz : AnalyticAt ℂ (z i) c := (z i).toContinuousLinearMap.analyticAt c
  have hw : AnalyticAt ℂ (w i) c := (w i).toContinuousLinearMap.analyticAt c
  have ha (f : ℂ → ℂ) (hf : ∀ a ∉ (pp i).lattice, DifferentiableAt ℂ f a) :
      AnalyticAt ℂ (fun v => f (z i v)) c := by
    have hd : DifferentiableOn ℂ f ((pp i).lattice : Set ℂ)ᶜ :=
      fun a h => (hf a h).differentiableWithinAt
    have h := (hd.analyticAt ((pp i).isClosed_lattice.isOpen_compl.mem_nhds (hc i))).comp hz
    exact h
  fin_cases b
  · exact hw.sub (ha _ fun a h => (trace_period_zeta_deriv (pp i) a h).differentiableAt)
  · exact ha _ fun a h => (trace_period_dx (pp i) a h).differentiableAt
  · exact ha _ fun a h => (trace_period_dy (pp i) a h).differentiableAt

variable {K Vars : Type} [Field K] [Algebra K ℂ]
def threeGridVectorField (r s : Fin 3 → Fin d → K) (g : Fin 3 → K)
    (l : Fin d) (j : Fin 3 × Fin 3) : MvPolynomial (Vars ⊕ (Fin 3 × Fin 3)) K :=
  ![C (s j.1 l) + X (Sum.inr (j.1,1)) * C (r j.1 l),
    X (Sum.inr (j.1,2)) * C (r j.1 l),
    (6 * X (Sum.inr (j.1,1)) ^ 2 - C (g j.1)) * C (r j.1 l)] j.2

#print axioms threeGridVectorAnalytic
end
end Q484.ChartPhysical
