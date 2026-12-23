import JMapBridgeN6LpEnergyRepresentative
import JMapBridgeN6ChartDensityPullback

namespace Q484.PackSeven
open MeasureTheory Filter Metric Q484.Arch

/- N6Mean, TeX 842–881. In n6CoreGeometricOperator take SpaceY = X,
Rep = n6LpRep J and subRep = n6LpSubRep J. After obtaining the same
v and vfun, use p = ιU u₀, fp = cut * f * den^M and fv = vfun, with the
given representatives hp and hv. Pass Gp, Gv and the seven conclusions
below for ip, iv, np, nv, boundU, boundV and charts at radius κ / M.
The original atlas and measure, the isometry J, the two representatives
and their local trivialization identities must be supplied geometrically.
Regularity, mean-value and section identification inputs remain with N6Mean. -/
theorem n6LpChartEnergy {X U : Type*} [MeasurableSpace X]
    [NormedAddCommGroup U] [InnerProductSpace ℝ U] {g : ℕ}
    (μ : Measure X) (J : U →ₗᵢ[ℝ] Lp ℂ 2 μ) (p v : U) (fp fv : X → ℂ)
    (hp : n6LpRep J p fp) (hv : n6LpRep J v fv)
    (center : X → Fin g → ℂ) (κ : ℝ) (M : ℕ)
    (metric : (Fin g → ℂ) → ℝ) (repP repV : X → (Fin g → ℂ) → ℂ)
    (atlas : ∀ x, ∃ (A : Set X) (D : Set (Fin g → ℂ))
        (z : X → Fin g → ℂ) (τ : (Fin g → ℂ) → X),
      MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
      (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
      closedBall (center x) (κ / M) ⊆ D ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ M * ‖repP x y‖ = ‖fp (τ y)‖) ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ M * ‖repV x y‖ = ‖fv (τ y)‖)) :
    let Gp := fun x : X => ‖J p x‖ ^ 2
    let Gv := fun x : X => ‖J v x‖ ^ 2
    Integrable Gp μ ∧ Integrable Gv μ ∧ (0 ≤ᵐ[μ] Gp) ∧ (0 ≤ᵐ[μ] Gv) ∧
    Real.sqrt (∫ y, Gp y ∂μ) ≤ ‖p‖ ∧ Real.sqrt (∫ y, Gv y ∂μ) ≤ ‖v‖ ∧
    ∀ x, ∃ (A : Set X) (D : Set (Fin g → ℂ))
        (z : X → Fin g → ℂ) (τ : (Fin g → ℂ) → X),
      MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
      (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
      closedBall (center x) (κ / M) ⊆ D ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ (2*M) * ‖repP x y‖ ^ 2 ≤ Gp (τ y)) ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ (2*M) * ‖repV x y‖ ^ 2 ≤ Gv (τ y)) := by
  intro Gp Gv
  have canonical (u : U) : n6LpRep J u (J u : X → ℂ) :=
    ⟨Lp.memLp (J u), Filter.EventuallyEq.rfl⟩
  obtain ⟨ip,np,_,boundU⟩ := n6LpEnergyRepresentative J p _ (canonical p)
  obtain ⟨iv,nv,_,boundV⟩ := n6LpEnergyRepresentative J v _ (canonical v)
  refine ⟨ip,iv,Filter.Eventually.of_forall np,Filter.Eventually.of_forall nv,
    boundU.le,boundV.le,?_⟩
  exact n6ChartDensityPair μ center (κ / M) metric M repP repV hp.2 hv.2 atlas

#print axioms n6LpChartEnergy
end Q484.PackSeven
