import Q484.HeightFull.ActionSpreadGeneric
import Q484.HeightFull.GeometricKernel
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open Q484.Height Q484.Geometry Q484.Readout Q484.Division Q484.Height.IntegralTorus Filter
open Q484.Projection.ProjectiveChart IsLocalRing
set_option maxHeartbeats 4500000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

variable {I K L A : Type} [LinearOrder I] [Fintype I] [Field K] [NumberField K]
  [Field L] [Algebra K L] [AddCommGroup A] [Algebra K ℂ]
  {G : Over (Spec (.of K))} [GrpObj G] [IsCommMonObj G]
  {C : AbelianVariety K} {S : PairIndex I → Over (Spec (.of K))}
local notation "B" => C.variety


open Q484.JointCrystal
theorem actionRankSections
    (f : ∀ j, S j ⟶ B)
    [∀ j, GrpObj (S j)] [∀ j, IsCommMonObj (S j)]
    [∀ j, IsMonHom (f j)]
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {e : C.variety.left ⟶ space (Fin 3) K} {r : PairIndex I → fieldRows B ℂ}
    (models : ∀ j, ActionMilneModel (C := C) (f j) e (r j))
    :
    (∀ j, ∀ y : C.variety.left, ∃ U : C.variety.left.Opens, y ∈ U ∧
      ∃ s : U.toScheme ⟶ (S j).left, s ≫ (f j).left = U.ι) ∧
    ∀ j, IsPullback (models j).inc (lineBase _) (f j) 1 := by
  constructor
  · intro j y
    obtain ⟨U,hy,s,h⟩ := windowMilneSections (models j) y
    exact ⟨U,hy,s.left,congrArg (fun m => m.left) h⟩
  · intro j
    rw [lineBase_unique (lineBase _) (models j).t]
    exact (models j).sq

#print axioms actionRankSections
end Q484.HeightFull
