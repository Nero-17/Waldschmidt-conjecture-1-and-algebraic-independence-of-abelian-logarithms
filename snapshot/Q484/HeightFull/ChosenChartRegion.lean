import Q484.HeightFull.ChosenChartUniform
namespace Q484.HeightGrid
open Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main
open Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] {d k m : ℕ} [NeZero (m^k)]
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]
local notation "G" => Multiplicative (Fin d → ZMod (m^k))
theorem chosenChartRegion (γ : J → Bool → (Fin d → ℂ) →ₗ[ℂ] ℂ)
    (C : ℝ) (huC : ∀ (A : FrameForms K d) (E : EllipticChart K)
      {Ω : Set (Fin d → ℝ)} {η ρ B : ℝ}, 0 < η → ρ ≤ 1 →
      (∀ x ∈ Ω, ∀ i, 0 ≤ x i ∧ x i ≤ 1) → generatorBalls (A.chart E) Ω η ρ B →
      generatorBalls (chosenChart A E γ) Ω η ρ (max B C))
    (A : FrameForms K d) (E : EllipticChart K) {periods : FW.Periods}
    {S : I ⊕ (Fin 2 ⊕ Fin 2) → Finset ℂ} {ok : G → Prop} {p v : ℕ} {r : ℝ}
    (h : DyadicGeometry (m := m) (k := k) A E periods S ok p v r)
    (hs : 1 ≤ smoothR m) :
    ∃ (bad : Finset G) (Ω : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card G ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Ωᶜ) ∧
      (∀ x ∈ Ω, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      generatorBalls (chosenChart A E γ) Ω η ((smoothR m)^v)⁻¹ W := by
  obtain ⟨X,bad,Ω,η,ρ,δ,B,_,balls,_,hb,hg,ht,hu,hB,hBm,hδ,hη,hρ,hη',_⟩ := h.unpack
  refine ⟨bad,Ω,η,δ,max B C,hb,hg,ht,hu,hδ,hη,hB.trans (le_max_left _ _),max_le_max hBm le_rfl,?_⟩
  apply huC A E hη' (inv_le_one_of_one_le₀ (one_le_pow₀ hs))
  · intro x hx i
    obtain ⟨hl,hr⟩ := hu x hx i
    exact ⟨hδ.le.trans hl,hr.trans (sub_le_self _ hδ.le)⟩
  · intro x hx
    obtain ⟨ha,hm⟩ := balls x hx
    exact ⟨fun i y hy => ha i y (Metric.closedBall_subset_closedBall hρ hy),
      fun y hy => hm y (Metric.closedBall_subset_closedBall hρ hy)⟩
#print axioms chosenChartRegion
end
end Q484.HeightGrid

