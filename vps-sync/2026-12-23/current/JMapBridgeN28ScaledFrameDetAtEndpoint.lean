import N28ScaledJetOperatorCompat
import Q484.Crystal.Legendre
import Q484.Katz.Entry77JetScale

namespace Q484.Katz

variable {K : Type} [NormedField K] [CharZero K] [IsUltrametricDist K] [CompleteSpace K]

/- Conditional bridge for Q484Recovery160, TeX 3258–3302. At its endpoint
determinant step instantiate n28_scaledFrameDetAtEndpoint with the actual
transport T, scale n, displacement δ, nonsingular CM center a and algebraic
initial slope e. Discharge frame, f0, g0, df0, dg0 from those same normalized
columns and their initial conditions. Pass this determinant to Recovery167
before removing the two unipotent factors. Replace these parameters at the
original call site and recheck both declarations. -/
theorem n28_scaledFrameDetAtEndpoint (δ a e : K) (n : ℕ) (_ha : a ≠ 0) (_ha1 : a ≠ 1) :
    let h := (2 : K)^n
    let u := δ/h
    let x := flexX u a h
    let d := fun f => algebraMap K (entry77Ring u) (h⁻¹) * flexJetD u a h f
    ∀ T : Matrix (Fin 2) (Fin 2) (entry77Ring u),
      (∀ j : Fin 2, d (T 0 j) = T 1 j ∧ d (d (T 0 j)) = -(x*(x-1))*T 0 j) →
      entry77Center u (T 0 0) = 1 → entry77Center u (T 0 1) = 0 →
      entry77Center u (d (T 0 0)) = e → entry77Center u (d (T 0 1)) = 1 →
      (T.map (entry77Endpoint u)).det = 1 := by
  intro h u x d T frame f0 g0 df0 dg0
  obtain ⟨_,_,ode,hf,hg,_,hdg,rows,_⟩ :=
    n28_scaledJetOperatorCompat δ a e n T frame f0 g0 df0 dg0
  have wr : entry77Endpoint u (T 0 0) * entry77Endpoint u (entry77ScaledD u a h (T 0 1)) -
      entry77Endpoint u (T 0 1) * entry77Endpoint u (entry77ScaledD u a h (T 0 0)) = 1 :=
    Q484.Crystal.legendre_wronskian (entry77ScaledD u a h) (entry77Scaled_prod u a h)
      (entry77Center u).toRingHom (entry77Endpoint u).toRingHom
      (entry77Scaled_constant u a h (pow_ne_zero n (by norm_num : (2 : K) ≠ 0)))
      (T 0 0) (T 0 1) (entry77ScaledX u a h) (ode 0) (ode 1) hf hg hdg
  rw [Matrix.det_fin_two]
  change entry77Endpoint u (T 0 0) * entry77Endpoint u (T 1 1) -
    entry77Endpoint u (T 0 1) * entry77Endpoint u (T 1 0) = 1
  rw [← rows 1, ← rows 0]
  exact wr

#print axioms n28_scaledFrameDetAtEndpoint
end Q484.Katz
