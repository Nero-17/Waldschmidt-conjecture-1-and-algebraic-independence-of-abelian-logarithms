import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.Height Filter Topology MvPolynomial
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
variable {d : ℕ} {K Vars : Type} [Field K] [Algebra K ℂ]

def threeGridParamField (r s : Fin 3 → Fin d → MvPolynomial Vars K) (g : Fin 3 → K)
    (l : Fin d) (j : Fin 3 × Fin 3) : MvPolynomial (Vars ⊕ (Fin 3 × Fin 3)) K :=
  ![rename Sum.inl (s j.1 l) + X (Sum.inr (j.1,1)) * rename Sum.inl (r j.1 l),
    X (Sum.inr (j.1,2)) * rename Sum.inl (r j.1 l),
    (6 * X (Sum.inr (j.1,1)) ^ 2 - C (g j.1)) * rename Sum.inl (r j.1 l)] j.2

theorem threeGridParamEval (x : Vars → ℂ) (b : Fin 3 × Fin 3 → ℂ) (p : MvPolynomial Vars K) :
    eval (Sum.elim x b) (MvPolynomial.map (algebraMap K ℂ) (rename Sum.inl p)) =
      eval₂Hom (algebraMap K ℂ) x p := by
  induction p using MvPolynomial.induction_on with
  | C c => simp
  | add p q hp hq => simp only [map_add,hp,hq]
  | mul_X p j hp => simp only [map_mul,hp,rename_X,map_X,eval_X,eval₂Hom_X',Sum.elim_inl]

theorem threeGridParamEval₂ (x : Vars → ℂ) (b : Fin 3 × Fin 3 → ℂ) (p : MvPolynomial Vars K) :
    eval₂ (algebraMap K ℂ) (Sum.elim x b) (rename Sum.inl p) =
      eval₂ (algebraMap K ℂ) x p := by
  simpa using threeGridParamEval x b p

theorem threeGridParamRate (pp : Fin 3 → PeriodPair)
    (z w : Fin 3 → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice)
    (r s : Fin 3 → Fin d → MvPolynomial Vars K) (g : Fin 3 → K)
    (x : Vars → ℂ) (hr : ∀ i l, z i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) x (r i l))
    (hs : ∀ i l, w i (symbolDirections M l) = eval₂Hom (algebraMap K ℂ) x (s i l))
    (hg : ∀ i, algebraMap K ℂ (g i) = (pp i).g₂ / 2)
    (u : Fin d → ℂ) (j : Fin 3 × Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => threeGridVector pp z w (c + ∑ l, (a • u) l • symbolDirections M l) j)
        (∑ l, u l * eval (Sum.elim x (threeGridVector pp z w (c + ∑ k, (t • u) k • symbolDirections M k)))
          (MvPolynomial.map (algebraMap K ℂ) (threeGridParamField r s g l j))) t := by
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
    simp [threeGridParamField,threeGridParamEval₂,threeGridVector,p,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      mul_left_comm,mul_assoc]
  · convert hx using 1
    · rfl
    simp [threeGridParamField,threeGridParamEval₂,threeGridVector,p,Finset.mul_sum,mul_left_comm,mul_assoc]
  · convert hy using 1
    · rfl
    simp [threeGridParamField,threeGridParamEval₂,threeGridVector,p,Finset.mul_sum,mul_left_comm,mul_assoc,hg]
#print axioms threeGridParamRate
end
end Q484.ChartPhysical



