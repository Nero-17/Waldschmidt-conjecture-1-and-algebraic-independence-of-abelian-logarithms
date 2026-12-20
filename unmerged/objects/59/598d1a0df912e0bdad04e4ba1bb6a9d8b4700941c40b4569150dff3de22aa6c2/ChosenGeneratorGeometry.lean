import Q484.HeightFull.ChosenGeneratorAxes
open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main
open Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]
theorem chosenGeneratorGeometry (e : Fin d ≃ Col I J) (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (S : I ⊕ (Fin 2 ⊕ Fin 2) → Finset ℂ)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ {F : Type} [Field F] (φ : F →+* ℂ) (h : φ (n:F) ≠ 0),
      let A := chosenGeneratorForms (H:=K) e φ (n:F) h Ω U hτ
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, ∀ u ∈ S i, ∀ t, A.z i (hpComplexCenter x) - u ≠ FW.period P t) → ok x) →
      (∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
        (∀ i, FW.away P (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
        A.safe E x ∧ (∀ j, ‖A.chart E x j‖ ≤ smoothR m^154) ∧
          ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - E.ζ (A.z i x)‖ ≤ smoothR m^v) →
      ∃ (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (A : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Aᶜ) ∧
      (∀ x ∈ A, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      generatorBalls (chosenGeneratorChart E e φ (n:F) h Ω U hτ) A η ((smoothR m)^v)⁻¹ W := by
  have h₀ : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
  obtain ⟨C,hC,hreg⟩ := chosenGeneratorRegion (K:=K) e n hn Ω U hτ
  refine ⟨C,hC,?_⟩
  filter_upwards [chosen_geometry_eventually _ E P S
    (chosenGeneratorAxes (K:=K) e (RingHom.id ℂ) n hn h₀ Ω U hτ P ha hb) hd hp hv,
    smooth_top.eventually (eventually_ge_atTop 1)] with m hm hs
  intro k hk nz F _ φ h A ok hok hphys
  apply hreg φ h E (periods:=P) (S:=S) (ok:=ok) (r:=(smoothR m^v)⁻¹) _ hs
  have he (s : Col I J) : chosenArgumentLinear e φ (n:F) h Ω U hτ s =
      chosenArgumentLinear e (RingHom.id ℂ) n h₀ Ω U hτ s := by
    ext x
    simp only [chosenArgumentLinear,LinearMap.coe_mk,AddHom.coe_mk,map_natCast,RingHom.id_apply]
  have hA : A = chosenGeneratorForms (H:=K) e (RingHom.id ℂ) n h₀ Ω U hτ := by
    unfold A chosenGeneratorForms
    simp only [he]
  change DyadicGeometry (m:=m) (k:=k) A E P S ok p v _
  rw [hA] at hok hphys ⊢
  exact hm k hk ok hok hphys
#print axioms chosenGeneratorGeometry
end
end Q484.HeightGrid
