import Q484.HeightFull.ChosenGeneratorGeometry
import Q484.HeightComplex.ChartPhysical
open Filter
namespace Q484.HeightGrid
open Q484.Crystal Q484.FourierCut Q484.Height Q484.Height.MarkedProjection Q484.Smooth Q484.Scales Q484.Readout Q484.ChartPhysical Q484.Main
open Q484.QuantTheta Q484.Mixed Q484.CompareFull
open scoped Classical
noncomputable section
variable {I J : Type} [Fintype I] [Fintype J] [DecidableEq J]
    [Fintype (Col I J)] [DecidableEq (Col I J)] {d : ℕ}
    {K : I ⊕ (Fin 2 ⊕ Fin 2) → Type} [∀ i, Fintype (K i)]
theorem chosenGeneratorPhysical [∀ i, IsEmpty (K i)] (e : Fin d ≃ Col I J) (n : ℕ) (hn : n ≠ 0)
    (Ω : (ℂ × ℂ) ≃ₗ[ℂ] (ℂ × ℂ)) (U : Matrix (Fin 2) (Fin 2) ℂ) (hτ : U.det ≠ 0)
    (P : FW.Periods) (ha : (Ω (1,0)).1 = P.a) (hb : (Ω (0,1)).1 = P.b)
    (E : EllipticChart K) (simple : ∀ z, E.S z = 0 → deriv E.S z ≠ 0)
    (zeros : ∀ z, E.S z = 0 → ∃ k, z = FW.period P k)
    {p v : ℕ} (hd : 0 < d) (hp : 1 ≤ p) (hv : 154 ≤ v) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ {F : Type} [Field F] (φ : F →+* ℂ) (h : φ (n:F) ≠ 0),
      let A := chosenGeneratorForms (H:=K) e φ (n:F) h Ω U hτ
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, E.S (A.z i (hpComplexCenter x)) ≠ 0) → ok x) →
      ∃ (bad : Finset (Multiplicative (Fin d → ZMod (m^k)))) (A : Set (Fin d → ℝ)) (η δ W : ℝ),
      bad.card * ⌊smoothR m⌋₊^40 ≤ Fintype.card (Multiplicative (Fin d → ZMod (m^k))) ∧
      (∀ x ∉ bad, ok x) ∧
      (∀ x ∉ bad, 3*η ≤ Metric.infDist (Q484.FourierCut.gridPoint (residuePoint x.toAdd)) Aᶜ) ∧
      (∀ x ∈ A, ∀ i, δ ≤ x i ∧ x i ≤ 1 - δ) ∧ 0 < δ ∧
      ((smoothR m)^v)⁻¹ ≤ η ∧ 1 ≤ W ∧ W ≤ max ((m:ℝ)^p) C ∧
      generatorBalls (chosenGeneratorChart E e φ (n:F) h Ω U hτ) A η ((smoothR m)^v)⁻¹ W := by
  have h₀ : RingHom.id ℂ (n:ℂ) ≠ 0 := by simpa using hn
  let A₀ := chosenGeneratorForms (H:=K) e (RingHom.id ℂ) n h₀ Ω U hτ
  let S : I ⊕ (Fin 2 ⊕ Fin 2) → Finset ℂ := fun _ => {0}
  obtain ⟨C,hC,hreg⟩ := chosenGeneratorGeometry e n hn Ω U hτ P ha hb E S hd hp hv
  refine ⟨C,hC,?_⟩
  filter_upwards [hreg,A₀.physical E P S simple zeros (fun _ => by simp [S])
    (fun i j => isEmptyElim j) (fun i j => isEmptyElim j) hv] with m hm phys
  intro k hk nz F _ φ h A ok hok
  refine hm k hk φ h ok ?_ ?_
  · intro x hx
    apply hok x
    intro i hi
    obtain ⟨t,ht⟩ := zeros _ hi
    exact hx i 0 (by simp [S]) t (by rw [sub_zero]; exact ht)
  · have he (s : Col I J) : chosenArgumentLinear e φ (n:F) h Ω U hτ s =
        chosenArgumentLinear e (RingHom.id ℂ) n h₀ Ω U hτ s := by
      ext x
      simp only [chosenArgumentLinear,LinearMap.coe_mk,AddHom.coe_mk,map_natCast,RingHom.id_apply]
    have hA : A = chosenGeneratorForms (H:=K) e (RingHom.id ℂ) n h₀ Ω U hτ := by
      unfold A chosenGeneratorForms
      simp only [he]
    change ∀ x : Fin d → ℂ, ‖x‖ ≤ 2 →
        (∀ i, FW.away P (S i) (4*(smoothR m^50)⁻¹) (A.z i x)) →
        A.safe E x ∧ (∀ j, ‖A.chart E x j‖ ≤ smoothR m^154) ∧
          ‖A.x x‖ ≤ smoothR m^v ∧ ∀ i, ‖A.t i x - E.ζ (A.z i x)‖ ≤ smoothR m^v
    rw [hA]
    exact phys
#print axioms chosenGeneratorPhysical
end
end Q484.HeightGrid
