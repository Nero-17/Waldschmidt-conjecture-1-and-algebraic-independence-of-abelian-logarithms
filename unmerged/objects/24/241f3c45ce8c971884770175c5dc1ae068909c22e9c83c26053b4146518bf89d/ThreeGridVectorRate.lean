import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Crystal Q484.FourierCut Q484.Height Filter Topology MvPolynomial
open scoped PeriodPair
noncomputable section
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
variable {d : ℕ} {K Vars : Type} [Field K] [Algebra K ℂ]

theorem threeGridVectorRate (pp : Fin 3 → PeriodPair)
    (z w : Fin 3 → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (M : Matrix (Fin d) (Fin d) ℂ) (c : Fin d → ℂ)
    (hc : ∀ i, z i c ∉ (pp i).lattice)
    (r s : Fin 3 → Fin d → K) (g : Fin 3 → K)
    (hr : ∀ i l, z i (symbolDirections M l) = algebraMap K ℂ (r i l))
    (hs : ∀ i l, w i (symbolDirections M l) = algebraMap K ℂ (s i l))
    (hg : ∀ i, algebraMap K ℂ (g i) = (pp i).g₂ / 2)
    (x : Vars → ℂ) (u : Fin d → ℂ) (j : Fin 3 × Fin 3) :
    ∀ᶠ t in 𝓝 (0 : ℂ),
      HasDerivAt (fun a : ℂ => threeGridVector pp z w (c + ∑ l, (a • u) l • symbolDirections M l) j)
        (∑ l, u l * eval (Sum.elim x (threeGridVector pp z w (c + ∑ k, (t • u) k • symbolDirections M k)))
          (MvPolynomial.map (algebraMap K ℂ) (threeGridVectorField r s g l j))) t := by
  obtain ⟨i,b⟩ := j
  let p := fun t : ℂ => c + ∑ l, (t • u) l • symbolDirections M l
  have dz := taylorAxisProjection M c u (z i) (fun l => algebraMap K ℂ (r i l)) (hr i)
  have dw := taylorAxisProjection M c u (w i) (fun l => algebraMap K ℂ (s i l)) (hs i)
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
    simp [threeGridVectorField,threeGridVector,p,Finset.mul_sum,mul_add,Finset.sum_add_distrib,
      mul_left_comm,mul_assoc]
  · convert hx using 1
    · rfl
    simp [threeGridVectorField,threeGridVector,p,Finset.mul_sum,mul_left_comm,mul_assoc]
  · convert hy using 1
    · rfl
    simp [threeGridVectorField,threeGridVector,p,Finset.mul_sum,mul_left_comm,mul_assoc,hg]
#print axioms threeGridVectorRate
end
end Q484.ChartPhysical

