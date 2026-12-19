import Q484.HeightFull.ChosenChartRegion
import Q484.HeightFull.ChosenGeneratorFrames
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main
open Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]
theorem chosenGeneratorRegion (e : Fin d ≃ Col I J) (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ {m k : ℕ} [NeZero (m^k)] {F : Type} [Field F]
      (φ : F →+* ℂ) (h : φ (n:F) ≠ 0)
      (E : EllipticChart K) {periods : FW.Periods}
      {S : I ⊕ (Fin 2 ⊕ Fin 2) → Finset ℂ}
      {ok : Multiplicative (Fin d → ZMod (m^k)) → Prop} {p v : ℕ} {r : ℝ},
      DyadicGeometry (m := m) (k := k) (chosenGeneratorForms e φ (n:F) h Ω U hτ) E periods S ok p v r →
      1 ≤ smoothR m →
      ∃ (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (A : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Aᶜ) ∧
      (∀ x ∈ A, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      generatorBalls (chosenGeneratorChart E e φ (n:F) h Ω U hτ) A η ((smoothR m)^v)⁻¹ W := by
  have hn' : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
  obtain ⟨C,hC,hu⟩ := chosenChartUniform (K:=K) (chosenGeneratorGamma e (RingHom.id ℂ) n hn' Ω U hτ)
  refine ⟨C,hC,?_⟩
  intro m k nz F _ φ h E periods S ok p v r geo hs
  have he : chosenGeneratorGamma e φ (n:F) h Ω U hτ =
      chosenGeneratorGamma e (RingHom.id ℂ) n hn' Ω U hτ := by
    funext j b
    cases b <;> simp only [chosenGeneratorGamma,Bool.false_eq_true,if_false,if_true]
    all_goals
      ext y
      simp only [LinearMap.neg_apply,chosenArgumentLinear,LinearMap.coe_mk,AddHom.coe_mk,
        map_natCast,RingHom.id_apply]
  simp only [chosenGeneratorChart_eq,he]
  exact chosenChartRegion _ C hu _ E geo hs
#print axioms chosenGeneratorRegion
end
end Q484.HeightGrid
