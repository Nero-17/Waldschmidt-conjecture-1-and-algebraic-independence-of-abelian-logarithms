import Q484.HeightFull.MarkedOrbitMilneAxis
import Q484.HeightFull.MarkedUnitKernelChoice
import Q484.HeightFull.ActionLocalSections
import Q484.HeightFull.SchemeFrames
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj Classical
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Height.IntegralTorus
open Q484.Projection.ProjectiveChart Q484.JointCrystal
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2500000
variable {K L : Type} [Field K] [Field L] [Algebra K L] [Algebra K ℂ]
  {C : AbelianVariety K} {T : Over (Spec (.of K))} [GrpObj T] [IsCommMonObj T]
  {π : T ⟶ C.variety} [IsMonHom π]
  [GrpObj (Q484.Mixed.schemeTorus K Unit)]
  {e : C.variety.left ⟶ space (Fin 3) K} {r : C.pointsOver ℂ}

theorem rankArchTorusKernel (law : CurveFieldTorusLaw K) (m : ActionMilneModel (C:=C) π e r) :
    let p : fieldRows T L →+ C.pointsOver L := mapFieldPoints (L:=L) π
    ∃ κ : p.ker ≃+ Additive Lˣ,
      (∀ t, (κ.symm t).val = Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ m.inc)) ∧
      Function.Surjective p ∧ (∀ y, (p y).toMul = y.toMul ≫ π) := by
  letI := m.hinc
  letI := m.inst3
  let p := mapFieldPoints (L:=L) π
  obtain ⟨rigid,heq,_⟩ := actionMilneKernel π m.inc m.sq
  have hm := actionKernel_mul (L:=L) π rigid (actionKernelLaw_of_group π rigid (actionMilneComult K law))
  rw [heq] at hm
  obtain ⟨κ,hk⟩ := MarkedProjectionData.hpKernelChoice π m.inc m.sq p (fun _ => rfl)
    (unitPoint K L Unit) unitPoint_bijective hm
  refine ⟨κ,fun t => Additive.toMul.injective (hk t),?_,fun _ => rfl⟩
  intro a
  have sections := action_local_sections π m.i m.complement m.charts
  obtain ⟨x,hx⟩ := local_section_surjective (fieldSpecMap K L) π sections a.toMul
  exact ⟨Additive.ofMul x,Additive.toMul.injective hx⟩

#print axioms rankArchTorusKernel
end Q484.HeightFull
