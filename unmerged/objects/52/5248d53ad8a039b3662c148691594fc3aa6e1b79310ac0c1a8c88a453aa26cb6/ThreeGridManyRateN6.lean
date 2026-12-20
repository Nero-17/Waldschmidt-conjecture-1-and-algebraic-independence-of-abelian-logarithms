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
variable {ι : Type} {d : ℕ}
variable (pp : ι → PeriodPair)
  (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)

def threeGridManyVectorN6 (v : Fin d → ℂ) (j : ι × Fin 3) : ℂ :=
  ![w j.1 v - tracePeriodZeta (pp j.1) (z j.1 v),
    ℘[pp j.1] (z j.1 v), ℘'[pp j.1] (z j.1 v)] j.2

theorem threeGridManyVectorN6Analytic (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice) (j : ι × Fin 3) :
    AnalyticAt ℂ (fun v => threeGridManyVectorN6 pp z w v j) c := by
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
def threeGridManyVectorN6Field (r s : ι → Fin d → K) (g : ι → K)
    (l : Fin d) (j : ι × Fin 3) : MvPolynomial (Vars ⊕ (ι × Fin 3)) K :=
  ![C (s j.1 l) + X (Sum.inr (j.1,1)) * C (r j.1 l),
    X (Sum.inr (j.1,2)) * C (r j.1 l),
    (6 * X (Sum.inr (j.1,1)) ^ 2 - C (g j.1)) * C (r j.1 l)] j.2

#print axioms threeGridManyVectorN6Analytic
end
end Q484.ChartPhysical
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.Height Filter Topology MvPolynomial
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
variable {ι : Type} {d : ℕ} {K Vars : Type} [Field K] [Algebra K ℂ]

def threeGridManyFieldN6 (r s : ι → Fin d → MvPolynomial Vars K) (g : ι → K)
    (l : Fin d) (j : ι × Fin 3) : MvPolynomial (Vars ⊕ (ι × Fin 3)) K :=
  ![rename Sum.inl (s j.1 l) + X (Sum.inr (j.1,1)) * rename Sum.inl (r j.1 l),
    X (Sum.inr (j.1,2)) * rename Sum.inl (r j.1 l),
    (6 * X (Sum.inr (j.1,1)) ^ 2 - C (g j.1)) * rename Sum.inl (r j.1 l)] j.2

theorem threeGridManyEvalN6 (x : Vars → ℂ) (b : ι × Fin 3 → ℂ) (p : MvPolynomial Vars K) :
    eval (Sum.elim x b) (MvPolynomial.map (algebraMap K ℂ) (rename Sum.inl p)) =
      eval₂Hom (algebraMap K ℂ) x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,rename_X,map_X,eval_X,eval₂Hom_X',Sum.elim_inl]

theorem threeGridManyEvalN6₂ (x : Vars → ℂ) (b : ι × Fin 3 → ℂ) (p : MvPolynomial Vars K) :
    eval₂ (algebraMap K ℂ) (Sum.elim x b) (rename Sum.inl p) =
      eval₂ (algebraMap K ℂ) x p := by
  simpa using threeGridManyEvalN6 x b p

theorem threeGridManyRateN6 (pp : ι → PeriodPair)
    (z w : ι → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice)
    (r s : ι → Fin d → MvPolynomial Vars K) (g : ι → K)
    (x : Vars → ℂ) (hr : ∀ i l, z i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) x (r i l))
    (hs : ∀ i l, w i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) x (s i l))
    (hg : ∀ i, algebraMap K ℂ (g i) = (pp i).g₂ / 2)
    (u : Fin d → ℂ) (j : ι × Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => threeGridManyVectorN6 pp z w (c + ∑ l, (a • u) l • symbolDirections M l) j)
        (∑ l, u l * eval (Sum.elim x (threeGridManyVectorN6 pp z w (c + ∑ k, (t • u) k • symbolDirections M k)))
          (MvPolynomial.map (algebraMap K ℂ) (threeGridManyFieldN6 r s g l j))) t := by
  obtain ⟨i,b⟩ := j
  let p := fun t : ℂ => c + ∑ l, (t • u) l • symbolDirections M l
  have dz := taylorAxisProjection M c u (z i) (fun l => eval₂Hom (algebraMap K ℂ) x (r i l)) (hr i)
  have dw := taylorAxisProjection M c u (w i) (fun l => eval₂Hom (algebraMap K ℂ) x (s i l)) (hs i)
  have hn : ∀ᶠ t in 𝓝 (0 : ℂ), z i (p t) ∉ (pp i).lattice := by
    have h : ∀ᶠ y in 𝓝 (z i (p 0)), y ∉ (pp i).lattice := by
      exact (pp i).isClosed_lattice.isOpen_compl.mem_nhds (show z i (p 0) ∉ (pp i).lattice by simpa [p] using hc i)
    exact (dz 0).continuousAt.eventually h
  filter_upwards [hn] with t ht
  have hb := (dw t).sub ((trace_period_zeta_deriv (pp i) _ ht).comp t (dz t))
  have hx := (trace_period_dx (pp i) _ ht).comp t (dz t)
  have hy := (trace_period_dy (pp i) _ ht).comp t (dz t)
  rw [neg_mul,sub_neg_eq_add] at hb
  fin_cases b
  · convert hb using 1
    · rfl
    simp [threeGridManyFieldN6,threeGridManyEvalN6₂,threeGridManyVectorN6,p,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      mul_left_comm,mul_assoc]
  · convert hx using 1
    · rfl
    simp [threeGridManyFieldN6,threeGridManyEvalN6₂,threeGridManyVectorN6,p,Finset.mul_sum,mul_left_comm,mul_assoc]
  · convert hy using 1
    · rfl
    simp [threeGridManyFieldN6,threeGridManyEvalN6₂,threeGridManyVectorN6,p,Finset.mul_sum,mul_left_comm,mul_assoc,hg]
#print axioms threeGridManyRateN6
end
end Q484.ChartPhysical





