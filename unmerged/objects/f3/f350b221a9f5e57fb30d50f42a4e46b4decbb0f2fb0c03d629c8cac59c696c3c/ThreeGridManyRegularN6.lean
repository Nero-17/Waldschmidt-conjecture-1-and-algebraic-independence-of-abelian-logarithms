import Q484.MixedSlots.ThreeGridManyRateN6
import Q484.MixedSlots.ThreeShiftLabels
import Q484.MixedSlots.ThreeGridTorsionEval
import Q484.MixedSlots.ThreeGridBetaRead
import Q484.MixedSlots.ThreeShiftBeta
import Q484.MixedSlots.ThreeGridVector
namespace Q484.ChartPhysical
open Q484.Height Q484.JointCrystal Q484.MixedSlots Q484.Crystal WeierstrassCurve.Affine
attribute [local instance] weierstrassAction
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 6000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [DecidableEq L] [Algebra L ℂ]
  {N D : ℕ} [NeZero N] {ι : Type} {E : ι → WeierstrassCurve.Affine K}
  (d : ∀ i, CurveBetti (E i) L) (e : Fin 6 ≃ Fin 3 × Fin 2)
  (slot : ι → Fin 2 ↪ Fin D)
  (hi : ∀ i, LinearIndependent ℝ ![(d i).Λ (1,0),(d i).Λ (0,1)])
open Q484.FourierCut Q484.Smooth Q484.Arch Q484.Mixed Q484.Local

def threeGridManyPullN6 (i : ι) : (Fin D → ℂ) →ₗ[ℂ] (Fin 6 → ℂ) where
  toFun v k := v (slot i (e k).2)
  map_add' := by intros; rfl
  map_smul' := by intros; rfl

def threeGridManyZN6 (i : ι) : (Fin D → ℂ) →ₗ[ℂ] ℂ :=
  (threeShiftArgument (E := fun _ => E i) (fun _ => d i) e 0).comp (threeGridManyPullN6 e slot i)

def threeGridManyWN6 (i : ι) : (Fin D → ℂ) →ₗ[ℂ] ℂ :=
  (threeShiftArgumentSecond e (threeShiftPeriods (E := fun _ => E i) (fun _ => d i)
    (fun _ => hi i)) 0).comp (threeGridManyPullN6 e slot i)

theorem threeGridManyRegularN6 :
    let trip := fun i => (fun _ : Fin 3 => d i)
    let pp := fun i => threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i) 0
    let coords := fun (x : Fin D → Fin N) (ij : ι × Fin 3) =>
      let i := ij.1
      threeGridVector (threeShiftPair (E := fun _ => E i) (trip i) (fun _ => hi i))
        (threeShiftArgument (E := fun _ => E i) (trip i) e)
        (threeShiftArgumentSecond e (threeShiftPeriods (E := fun _ => E i) (trip i) (fun _ => hi i)))
        (fun k => (gridPoint (fun a => x (slot i (e a).2)) k : ℂ)) (0,ij.2)
    let regular := fun x : Fin D → Fin N => ∀ i, ((x (slot i 0)).val : ZMod N) ≠ 0 ∨
      ((x (slot i 1)).val : ZMod N) ≠ 0
    let z := threeGridManyZN6 d e slot
    let w := threeGridManyWN6 d e slot hi
    ∀ a, regular a →
      let c := fun j => (gridPoint a j : ℂ)
      (∀ i, z i c ∉ (pp i).lattice) ∧ coords a = threeGridManyVectorN6 pp z w c := by
  intro trip pp coords regular z w a ha c
  refine ⟨?_,rfl⟩
  intro i h
  change z i c ∈ ((pp i).lattice : Set ℂ) at h
  rw [← threeShiftPeriods_range (E := fun _ => E i) (trip i) (fun _ => hi i) 0] at h
  obtain ⟨v,hv⟩ := h
  let x := (a (slot i 0)).val
  let y := (a (slot i 1)).val
  have eq : (d i).Λ ((x : ℤ),(y : ℤ)) = (d i).Λ (N • v) := by
    rw [map_nsmul]
    change (trip i 0).Λ _ = N • (trip i 0).Λ v
    rw [hv,threeShiftLatticeLinear (E := fun _ => E i) (trip i) 0,nsmul_eq_mul]
    have hn : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (NeZero.ne _)
    simp only [z,threeGridManyZN6,LinearMap.comp_apply,threeGridManyPullN6,
      threeShiftArgument,LinearMap.coe_mk,AddHom.coe_mk,Equiv.apply_symm_apply,c,gridPoint,x,y]
    push_cast
    field_simp
    <;> ring
  have hx := (d i).hinj eq
  have zero (u : ℕ) (v : ℤ) (hv : (u : ℤ) = N • v) : (u : ZMod N) = 0 := by
    have hz := congrArg (fun a : ℤ => (a : ZMod N)) hv
    simpa [nsmul_eq_mul] using hz
  exact (ha i).elim (fun h => h (zero x v.1 (congrArg Prod.fst hx)))
    (fun h => h (zero y v.2 (congrArg Prod.snd hx)))
#print axioms threeGridManyRegularN6
end
end Q484.ChartPhysical
