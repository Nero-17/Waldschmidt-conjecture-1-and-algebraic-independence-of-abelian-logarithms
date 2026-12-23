import JMapBridgeN6ChartPairEnergy
import JMapBridgeN6CutSectionRepresentative

namespace Q484.PackSeven
open Q484.Arch Q484.Projection MeasureTheory Metric

/- N6Mean: in n6MeanFactoredJetOperator supply hcut, corr and sectionEst
   from this conjunction at the same η, κ, M and section. Instantiate μ,
   Gp,Gv and their integral bounds with the global cutoff and correction.
   The volume charts, density comparisons, continuous representatives,
   frame identities and local differentiability must come from the actual
   geometric model. The coefficient and jet budgets remain separate. -/
theorem n6LocalMeanInputs {g M : ℕ} {X Sec Y : Type*} [MeasurableSpace Y]
    {η κ : ℝ} (hη : 0 < η)
    (metric normH : (Fin g → ℂ) → ℝ) (center : X → Fin g → ℂ)
    (value : Sec → X → ℂ) (sec : Sec) (den f cut v u : X → ℂ)
    (P V : X → (Fin g → ℂ) → ℂ) (U V₀ : ℝ)
    (μ : Measure Y) (Gp Gv : Y → ℝ)
    (ip : Integrable Gp μ) (iv : Integrable Gv μ)
    (np : 0 ≤ᵐ[μ] Gp) (nv : 0 ≤ᵐ[μ] Gv)
    (hU : Real.sqrt (∫ y, Gp y ∂μ) ≤ U)
    (hV₀ : Real.sqrt (∫ y, Gv y ∂μ) ≤ V₀)
    (charts : ∀ x, ∃ (A : Set Y) (D : Set (Fin g → ℂ))
      (z : Y → Fin g → ℂ) (τ : (Fin g → ℂ) → Y),
      MeasurableSet A ∧ MeasurableSet D ∧ Measurable z ∧ Measurable τ ∧
      (μ.restrict A).map z = volume.restrict D ∧ (∀ y ∈ A, τ (z y) = y) ∧
      closedBall (center x) (κ / M) ⊆ D ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ (2*M) * ‖P x y‖^2 ≤ Gp (τ y)) ∧
      (∀ᵐ y ∂volume.restrict (closedBall (center x) (κ / M)),
        metric y ^ (2*M) * ‖V x y‖^2 ≤ Gv (τ y)))
    (hm : ∀ x, ContinuousOn metric (closedBall (center x) (κ / M)))
    (cp : ∀ x, Continuous (P x)) (cv : ∀ x, Continuous (V x))
    (hden : ∀ x, normH (center x) = ‖den x‖)
    (cutDef : ∀ x, cut x = (n6Cut η normH (center x) : ℂ))
    (sectionDef : ∀ x, value sec x = cut x * f x * den x ^ M - v x)
    (hu : ∀ x, ‖u x‖ = metric (center x))
    (hP : ∀ x, P x (center x) * u x ^ M = cut x * f x * den x ^ M)
    (hS : ∀ x, (P x (center x) - V x (center x)) * u x ^ M = value sec x)
    (dP : ∀ x, ∀ y ∈ closedBall (center x) (κ / M),
      2 * η < normH y → DifferentiableAt ℂ (P x) y)
    (dS : ∀ x, ∀ y ∈ closedBall (center x) (κ / M), DifferentiableAt ℂ (P x - V x) y) :
    (∀ x, 2 * η ≤ ‖den x‖ → cut x = 1) ∧
    (∀ x, 4 * η ≤ ‖den x‖ → ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (center x) (κ / M), 2 * η < normH y → DifferentiableAt ℂ F y) ∧
      ‖v x‖ = ‖F (center x)‖ * metric (center x) ^ M ∧
      Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖F y‖^2) ≤ V₀) ∧
    (∀ x, ∃ F : (Fin g → ℂ) → ℂ, Continuous F ∧
      (∀ y ∈ closedBall (center x) (κ / M), DifferentiableAt ℂ F y) ∧
      ‖value sec x‖ = ‖F (center x)‖ * metric (center x) ^ M ∧
      Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖F y‖^2) ≤ U + V₀) := by
  let S := fun x => P x - V x
  have hV (x : X) (y : Fin g → ℂ) : V x y = P x y - S x y :=
    (sub_sub_cancel (P x y) (V x y)).symm
  obtain ⟨hcut,dV,nV,nS⟩ := n6CutSectionRepresentative (M := M) (κ := κ)
    hη metric normH center den f cut v (value sec) u P S V hden cutDef sectionDef
    hu hV hP hS dP dS
  have energy (x : X) :
      Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖V x y‖^2) ≤ V₀ ∧
      Real.sqrt (∫ y in closedBall (center x) (κ / M), metric y ^ (2*M) * ‖S x y‖^2) ≤ U + V₀ := by
    obtain ⟨A,D,z,τ,hA,hD,hz,hτ,hchart,hinv,hball,bp,bv⟩ := charts x
    exact n6ChartPairEnergy μ A D z τ hA hD hz hτ hchart hinv (center x) (κ / M)
      hball metric (P x) (V x) M (hm x) (cp x).continuousOn (cv x).continuousOn
      Gp Gv ip iv np nv bp bv U V₀ hU hV₀
  exact ⟨hcut, fun x _ => ⟨V x,cv x,dV x,nV x,(energy x).1⟩,
    fun x => ⟨S x,(cp x).sub (cv x),dS x,nS x,(energy x).2⟩⟩

#print axioms n6LocalMeanInputs
end Q484.PackSeven
