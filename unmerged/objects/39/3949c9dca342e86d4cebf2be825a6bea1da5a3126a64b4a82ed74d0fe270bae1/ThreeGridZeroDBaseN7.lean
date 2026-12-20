import Q484.MixedSlots.ThreeGridZeroBaseN7
import Q484.MixedSlots.ThreeGridZeroCurveN7
import Q484.MixedSlots.ThreeGridRawSourceReadN6
import Q484.MixedSlots.ThreeShiftLedgerBettiN7
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut Q484.Local
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open Q484.Crystal.NeroFirstCopy
open scoped PeriodPair Classical
attribute [local instance] weierstrassAction
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true

theorem threeGridZeroDBaseN7 {I J Vars : Type} [Fintype I] [DecidableEq I] [Fintype J]
    [Fintype Vars] {k d m n order size height bits R : ℕ} [NeZero (m^n)]
    (w : J → Fin k → I × Fin 4) (first : Fin k) (e : Coord I J ≃ Fin d)
    {K Ext F : Type} [Field K] [Field Ext] [Field F] [Algebra K Ext] [DecidableEq Ext]
    [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Normal K F] [Normal K Ext] [Algebra K ℂ] [IsGalois F Ext]
    {curve : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (curve a) Ext)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod (m^n)))ˣ)
    (hU : ∀ γ : Ext ≃ₐ[K] Ext, (U (γ.restrictNormal F)).val =
        physical w first (fun a => (c a).finiteMatrix (m^n) (NeZero.ne (m^n)) γ) e)
    (aux : Fin 6 ≃ Fin 3 × Fin 2) (σ : F →ₐ[K] ℂ)
    (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    let E := fun i => curve (original w first i)
    let betti : ∀ i, CurveBetti (E i) Ext := fun i => c (original w first i)
    let slot := threeGridSlotN6 e
    let N := m^n
    let G := Multiplicative (Fin d → ZMod (m^n))
    ∀ (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)]),
    (∀ i, threeShiftParam (E := fun _ => E i) (fun _ => betti i) (fun _ => hi i) 0) →
    Fintype.card (Label I J) * R^40 ≤ (m^n)^2 →
    ∀ (δ : ℂ) (Ω₀ : Label I J → Matrix (Fin 2) (Fin 2) ℂ),
    (∀ i, IsUnit (Ω₀ i).det) →
    (receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0 →
    (∀ i, Ω₀ i = threeShiftPeriods (E := fun _ => E i)
      (fun _ => betti i) (fun _ => hi i) 0) →
    let D := receiveMatrix e δ (fun i => δ • (Ω₀ i)⁻¹)
    (∀ (γ : Ext ≃ₐ[K] Ext) (y : G) (a : Label I J),
      γ • threeGridBettiSlotPointN7 (E := E) betti (Equiv.refl G) slot y a =
        threeGridBettiSlotPointN7 (E := E) betti (Equiv.refl G) slot
          (threeGridAction (Equiv.refl G) (U (γ.restrictNormal F)) y) a) ∧
    let trip := fun i : (Label I J) => (fun _ : Fin 3 => betti i)
    let pp := fun i : (Label I J) => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin (m^n)) (ij : (Label I J) × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin (m^n)) → Prop := fun x : Fin d → Fin (m^n) => ∀ i, ((x (slot i 0)).val : ZMod (m^n)) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod (m^n)) ≠ 0
    let good := fun y : G => regular (residuePoint y.toAdd)
    threeGridPhysicalRegularReadN6 (Vars := Vars) (J := order) (L := size) (m := m) (R := R)
      (H := height) (bits := bits) (Equiv.refl G) (Equiv.refl G) U σ pp coords regular
      (fun i => threeGridDReadN7 e δ D i 0) (fun i => threeGridDReadN7 e δ D i 1) := by
  intro E betti slot N G hi param budget δ Ω₀ hΩ htan hper D
  obtain ⟨act,base⟩ := threeGridZeroBaseN7 (Vars := Vars) (order := order) (size := size)
    (height := height) (bits := bits) (R := R) w first e c U hU aux σ hσ hi param budget
  refine ⟨act,?_⟩
  obtain ⟨hz,hw⟩ := threeGridZeroDirectionsN7 e betti aux hi δ Ω₀ hΩ htan hper
  intro trip pp coords regular good
  unfold D
  rw [← hz, ← hw]
  exact base

#print axioms threeGridZeroDBaseN7
end Q484.ChartPhysical
