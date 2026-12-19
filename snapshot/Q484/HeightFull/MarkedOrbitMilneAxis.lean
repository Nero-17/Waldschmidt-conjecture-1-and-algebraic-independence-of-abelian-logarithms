import Q484.HeightFull.MarkedOrbitScalar
import Q484.HeightFull.ActionMilneKernel
import Q484.HeightFull.ActionMilneComult
import Q484.HeightFull.GeometricKernel
import Q484.HeightFull.MarkedOrbitChart
import Q484.HeightFull.TwistSchemeRows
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

theorem markedOrbitAxis (law : CurveFieldTorusLaw K) (m : ActionMilneModel (C:=C) π e r)
    (base : fieldRows T L) (s : L) :
    ∃ coord : fieldRows T L → L, (∀ x (t : Lˣ),
      coord (x + Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ m.inc)) = coord x * (t : L)) ∧
      ∀ t : Lˣ, coord (base + Additive.ofMul (unitPoint K L Unit (fun _ => Additive.ofMul t) ≫ m.inc)) = s * (t : L) := by
  letI := m.hinc
  obtain ⟨rigid,heq,hmon⟩ := actionMilneKernel π m.inc m.sq
  have hm := actionKernel_mul (L:=L) π rigid (actionKernelLaw_of_group π rigid (actionMilneComult K law))
  rw [heq] at hm
  let a : Additive Lˣ → fieldRows T L := fun t => Additive.ofMul (unitPoint K L Unit (fun _ => t) ≫ m.inc)
  have ha (x y) : a (x+y) = a x + a y := Additive.toMul.injective (hm x y)
  let axis : Additive Lˣ →+ fieldRows T L := {
    toFun := a
    map_zero' := by simpa using (add_left_cancel (show a 0 + a 0 = a 0 + 0 by rw [← ha,add_zero,add_zero]))
    map_add' := ha }
  have inj : Function.Injective axis := by
    intro x y h
    have he : unitPoint K L Unit (fun _ => x) = unitPoint K L Unit (fun _ => y) :=
      m.sq.hom_ext (congrArg Additive.toMul h) (lineBase_unique _ _)
    exact congrFun ((unitPoint_bijective (K:=K) (L:=L) (J:=Unit)).1 he) ()
  exact markedOrbitScalar axis inj base s

#print axioms markedOrbitAxis
end Q484.HeightFull
