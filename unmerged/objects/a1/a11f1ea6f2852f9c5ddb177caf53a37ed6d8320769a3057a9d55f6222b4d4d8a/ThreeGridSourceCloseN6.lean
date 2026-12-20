import Q484.MixedSlots.ThreeGridRegularCloseN6
import Q484.MixedSlots.ThreeGridProjectionN6
import Q484.Crystal.ExceptionNeroRealizationSourceRepresentation
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.Crystal Q484.MixedSlots Q484.Crystal.NeroFirstCopy
open Q484.Smooth Q484.Arch Q484.Mixed Q484.FourierCut Q484.Local
attribute [local instance] weierstrassAction
open scoped Classical PeriodPair
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency true
theorem threeGridSourceCloseN6 {d N J m L H bits R k : ℕ} [NeZero N]
    {F A I B : Type} [Field F] [Fintype A] [DecidableEq A] [Fintype I] [Fintype B]
    {K Ext Vars : Type} [Field K] [Field Ext] [Algebra K Ext]
    [DecidableEq Ext] [Algebra Ext ℂ] [Algebra K F] [Algebra F Ext] [IsScalarTower K F Ext]
    [Fintype Vars] [Normal K F] [Normal K Ext] [Algebra K ℂ] [IsGalois F Ext]
    (w : B → Fin k → I × Fin 4) (first : Fin k) (r : Coord I B ≃ Fin d)
    {W : I × Fin 4 → WeierstrassCurve.Affine K} (c : ∀ a, CurveBetti (W a) Ext)
    (fixed : ∀ g : Ext ≃ₐ[K] Ext, g.restrictNormal F = 1 →
      ∀ a, ∀ x : killedBy N (WeierstrassCurve.Affine.Point ((W a).baseChange Ext)), g • x.val = x.val)
    (e : Multiplicative (Fin d → ZMod N) ≃ A) (s : Equiv.Perm A)
    (aux : Fin 6 ≃ Fin 3 × Fin 2)
    (ind : ∀ a, LinearIndependent ℝ ![(c a).Λ (1,0),(c a).Λ (0,1)])
    (param : ∀ a, threeShiftParam (E := fun _ => W a) (fun _ => c a) (fun _ => ind a) 0)
    (budget : Fintype.card (Label I B) * R^40 ≤ N^2)
    (σ : F →ₐ[K] ℂ) (hσ : ∀ a, σ a = algebraMap Ext ℂ (algebraMap F Ext a)) :
    ∃ U : (F ≃ₐ[K] F) →* (Matrix (Fin d) (Fin d) (ZMod N))ˣ,
    (∀ g : Ext ≃ₐ[K] Ext, (U (g.restrictNormal F)).val =
        physical w first (fun i => (c i).finiteMatrix N (NeZero.ne N) g) r) ∧
    let E := fun i => W (original w first i)
    let betti := fun i => c (original w first i)
    let slot := threeGridSlotN6 r
    let hi := fun i => ind (original w first i)
    let trip := fun i : (Label I B) => (fun _ : Fin 3 => betti i)
    let pp := fun i : (Label I B) => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin d → Fin N) (ij : (Label I B) × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) aux)
        (threeShiftArgumentSecond aux (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (aux a).2)) k : ℂ)) (0,ij.2)
    let regular : (Fin d → Fin N) → Prop := fun x : Fin d → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0

    threeGridPhysicalRegularN6 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
      (H := H) (bits := bits) e s U σ pp coords regular
      (threeGridManyZN6 betti aux slot) (threeGridManyWN6 betti aux slot hi) := by
  obtain ⟨U,hU⟩ := sourceRepresentation w first c N F fixed r
  refine ⟨U,hU,?_⟩
  exact threeGridRegularCloseN6 (Vars := Vars) (J := J) (L := L) (m := m) (R := R)
    (H := H) (bits := bits) (fun i => W (original w first i)) (fun i => c (original w first i))
    (threeGridSlotN6 r) e s U aux (threeGridProjectionN6 w first r c U hU)
    (fun i => ind (original w first i)) (fun i => param (original w first i)) budget σ hσ
#print axioms threeGridSourceCloseN6
end Q484.ChartPhysical
