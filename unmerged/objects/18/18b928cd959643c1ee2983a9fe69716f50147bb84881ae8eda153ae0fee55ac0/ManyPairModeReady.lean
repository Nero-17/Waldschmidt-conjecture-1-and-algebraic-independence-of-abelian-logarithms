import Q484.JointCrystal.ManyPairModeData
import Q484.JointCrystal.ManyPairModeGeometry
open Q484.CompareFull Q484.Scales Q484.Smooth Q484.FourierCut Filter
namespace Q484.JointCrystal
open Q484.CrystalFull Q484.Height Q484.Height.MarkedProjection Q484.Height.ComplexFactor Matrix
noncomputable section
set_option maxHeartbeats 2300000
variable {ι : Type} [Fintype ι] [DecidableEq ι] {d : ℕ}
  (h : Fin d ≃ Letter ι) (A : Q484.CrystalFull.Frame ℂ) (U : ι → Q484.CrystalFull.Frame ℂ)
local notation "τ" => (2*Real.pi*Complex.I : ℂ)

theorem manyPairModeReady
    (E : Option ι × Fin 2 → EllipticChart (fun _ : Option ι × Fin 2 => Empty))
    (periods : Option ι × Fin 2 → FW.Periods)
    (Λ η : Option ι × Fin 2 → ℤ × ℤ →+ ℂ)
    (hΛ : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 0 r =
      Λ i (if r = 0 then (1,0) else (0,1)))
    (hη : ∀ (i : Option ι × Fin 2) (r : Fin 2), τ * (i.1.elim A U)⁻¹ 1 r =
      η i (if r = 0 then (1,0) else (0,1)))
    (sigma : ∀ i, SigmaPeriods (E i).S (Λ i) (η i))
    (period_eq : ∀ i k, Λ i k = FW.period (periods i) k)
    (zeros : ∀ i z, (E i).S z = 0 → ∃ k, z = FW.period (periods i) k)
    {p v : ℕ} (hp : 1 ≤ p) (hv : 154 ≤ v) :
    let S := fun _ : Option ι × Fin 2 => ({0} : Finset ℂ)
    ∃ _data : FW.ManyModeData E (manyPairIndex h) (manyPairPeriod h A U) periods S,
      modeTorColumns (manyPairPeriod h A U) (manyPairIndex h) ∧
      ∀ᶠ m : ℕ in atTop, ∀ k : ℕ, 1 ≤ k → ∀ [NeZero (m^k)],
      ∀ ok : HpGrid d (m^k) → Prop,
      (∀ x, (∀ i, ∀ u ∈ S i, ∀ t,
        (manyPairForms h A U).z i (hpComplexCenter x) - u ≠ FW.period (periods i) t) → ok x) →
      ManyDyadicGeometry (m := m) (k := k) (manyPairForms h A U) E periods S ok p v
        ((smoothR m^v)⁻¹) := by
  intro S
  obtain ⟨data⟩ := manyPairModeData h A U E periods Λ η hΛ hη sigma period_eq zeros
  refine ⟨data,manyPairModeGeometry h A U E periods ?_ ?_ data hp hv⟩
  · intro i
    simpa [period_eq,FW.period] using hΛ i 0
  · intro i
    simpa [period_eq,FW.period] using hΛ i 1

#print axioms manyPairModeReady
end
end Q484.JointCrystal
