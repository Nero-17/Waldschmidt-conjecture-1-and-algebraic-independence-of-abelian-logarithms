import Q484.MixedSlots.ThreeGridZeroCloseStrongN7
import Q484.MixedSlots.ThreeGridZeroCurveN7
namespace Q484.ChartPhysical
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut
open scoped Classical
set_option maxHeartbeats 4500000
set_option backward.isDefEq.respectTransparency true






open MvPolynomial Q484.Local
open Filter Topology Matrix

open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots WeierstrassCurve.Affine
open scoped PeriodPair
open Q484.Crystal.NeroFirstCopy
theorem threeGridRegularMatch23 {d N J m L H bits R : ℕ} [NeZero N] {F A : Type} [Field F] [Fintype A] [DecidableEq A] {K Ext Vars I J₀ : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Fintype I] [DecidableEq I] [Fintype J₀] [Normal K F] [Normal K Ext] [Algebra K ℂ]
    (E : (Label I J₀) → WeierstrassCurve.Affine K)
    [IsGalois F Ext] (betti : ∀ i, CurveBetti (E i) Ext) (coord : Coord I J₀ ≃ Fin d)
    (e : (Multiplicative (Fin d → ZMod N)) ≃ A) (s : Equiv.Perm A)
    (U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (act : ∀ (g : Ext ≃ₐ[K] Ext) i (x : Fin d → ZMod N) k,
      (U (g.restrictNormal F)).val.mulVec x ((threeGridSlotN6 coord) i k) =
        ((betti i).finiteMatrix N (NeZero.ne N) g).mulVec (fun l => x ((threeGridSlotN6 coord) i l)) k)
    (hi : ∀ i, LinearIndependent ℝ ![(betti i).Λ (1,0),(betti i).Λ (0,1)])
    (param : ∀ i, threeShiftParam (E := fun _ => E i) (fun _ => betti i) (fun _ => hi i) 0)
    (δ : ℂ) (Ω₀ : Label I J₀ → Matrix (Fin 2) (Fin 2) ℂ)
    (hΩ : ∀ i, IsUnit (Ω₀ i).det)
    (htan : (receiveMatrix coord δ (fun i => δ • (Ω₀ i)⁻¹)).det ≠ 0)
    (hper : ∀ i, Ω₀ i = threeShiftPeriods (E := fun _ => E i)
      (fun _ => betti i) (fun _ => hi i) 0)
    (budget : Fintype.card (Label I J₀) * R^40 ≤ N^2) (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    let trip := fun i : (Label I J₀) => (fun _ : Fin 3 => betti i)
    let pp := fun i : (Label I J₀) => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin N) (ij : (Label I J₀) × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x ((threeGridSlotN6 coord) i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin N) → Prop := fun x : Fin d → Fin N => ∀ i, ((x ((threeGridSlotN6 coord) i 0)).val : ZMod N) ≠ 0 ∨
      ((x ((threeGridSlotN6 coord) i 1)).val : ZMod N) ≠ 0
    let good := fun y : A => regular (residuePoint ((e.trans s).symm y).toAdd)
    threeGridZeroPhysicalRegularReadN7 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular
      (fun i => threeGridDReadN7 coord δ (receiveMatrix coord δ (fun l => δ • (Ω₀ l)⁻¹)) i 0)
      (fun i => threeGridDReadN7 coord δ (receiveMatrix coord δ (fun l => δ • (Ω₀ l)⁻¹)) i 1) := by
  intro trip pp coords regular good
  obtain ⟨hz, hw⟩ := threeGridZeroDirectionsN7 coord betti aux hi δ Ω₀ hΩ htan hper
  rw [← hz, ← hw]
  exact threeGridZeroRegularCloseReadN7 (Vars := Vars) (J := J) (L := L) (m := m)
    (R := R) (H := H) (bits := bits) E betti (threeGridSlotN6 coord) e s U aux act hi param budget σ hσ
#print axioms threeGridRegularMatch23
end Q484.ChartPhysical
