import Q484.JointCrystal.Entry75JinSelection
import Q484.HeightFull.ActionPicLines
import Q484.HeightFull.ActionPolarSupply
import Q484.HeightFull.ActionProductFinite
import Q484.HeightFull.ActionRankSingleFinite
import Q484.HeightFull.ActionAssemble
import Q484.HeightFull.MarkedUnitOrbitNatural
import Q484.SingleCrystal.ChainNodeMarkRead

namespace Q484.JointCrystal
open Q484.HeightFull Q484.Height Q484.Height.MarkedUnit Q484.Geometry
open CategoryTheory AlgebraicGeometry CategoryTheory.Limits WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
set_option maxHeartbeats 9000000
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 500000
set_option backward.isDefEq.respectTransparency true
attribute [local instance] ActionJinModel.group ActionJinModel.comm ActionMilneModel.inst3

theorem chainMilneSelection {K I : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [LinearOrder I] [Fintype I] [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    {g₂ g₃ : K} [(markedShort g₂ g₃).IsElliptic]
    [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    {D : Type} [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    {jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆}
    (S₁ : Entry75JinSelection g₂ g₃ D jin)
    (pic : ∀ x : S₁.M.A.points, x ≠ 0 →
      ∃ (T : Over (Spec (.of K))) (_ : GrpObj T) (_ : IsCommMonObj T)
        (π : T ⟶ S₁.M.A.variety) (_ : IsMonHom π), Nonempty (ActionPicBundle π S₁.M.e x))
    (points : I → S₁.M.A.points) (ind : LinearIndependent ℤ points) (n : ℕ) (hn : 2 ≤ n) :
    ∃ (Z : Over (Spec (.of K))) (_ : GrpObj Z) (_ : IsCommMonObj Z) (_ : LocallyOfFiniteType Z.hom)
    (P : schemePoints Z (Over.mk (𝟙 (Spec (.of K)))))
    (H : PairIndex I → Over (Spec (.of K)))
    (f : ∀ j, H j ⟶ S₁.M.A.variety)
    (r : Z ⟶ (∏ᶜ fun _ : I => S₁.M.A.variety)) (v : Z ⟶ (∏ᶜ H))
    (_ : IsPullback r v (fibreBaseArrow I S₁.M.A.variety) (fibreTupleArrow f))
    (_ : ∀ j, GrpObj (H j)) (_ : ∀ j, IsCommMonObj (H j)) (_ : ∀ j, IsMonHom (f j))
    (_ : ∀ k, IsMonHom (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) k)) (_ : ∀ j, IsMonHom (v ≫ Pi.π H j))
    (_ : ∀ j : PairIndex I, ActionMilneModel (f j) S₁.M.e
      (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
        ((n : ℤ) • markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) j.val.2) P))),
    (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P) = points := by
  have lines := actionPicLines (C := S₁.M.A) S₁.M.e g₂ g₃ S₁.M.he S₁.range_eq S₁.uK S₁.rep pic
  have supply := actionPolarSupply (C := S₁.M.A) S₁.M.e g₂ g₃ S₁.uK S₁.rep lines
  have nz (j : PairIndex I) : (n : ℤ) • points j.val.2 ≠ 0 :=
    markedIndependentZsmul ind j.val.2 _ (by omega)
  choose H grp comm f mon src using fun j : PairIndex I => supply _ (nz j)
  letI : ∀ j, GrpObj (H j) := grp
  letI : ∀ j, IsCommMonObj (H j) := comm
  letI : ∀ j, IsMonHom (f j) := mon
  have nc (j : PairIndex I) : restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ)
      ((n : ℤ) • points j.val.2) ≠ 0 := by
    intro h
    exact nz j (fieldPoints_injective K ℂ S₁.M.A.variety
      (h.trans (map_zero (restrictPoints S₁.M.A.variety (fieldPointArrow K ℂ))).symm))
  choose m hm using fun j => actionPolarSource (C := S₁.M.A) (f j) S₁.M.e g₂ g₃
    S₁.uK S₁.rep _ (nc j) (Classical.choice (src j))
  obtain ⟨Z,r,v,sq,zgrp,zcomm,hu,hv⟩ := actionProduct_exists f
  have fin := actionProduct_locallyOfFiniteType f r v sq (fun j => (actionRankSingleFinite (m j)).2.2)
  have sections := fun j => action_local_sections (f j) (m j).i (m j).complement (m j).charts
  choose y hy using fun j : PairIndex I =>
    local_section_surjective (𝟙 (Spec (.of K))) (f j) (sections j) (points j.val.1).toMul
  obtain ⟨P,hP,_⟩ := actionProduct_mark f r v sq (fun i => (points i).toMul) y hy
  have he : (fun i => markedGroundMap (r ≫ Pi.π (fun _ : I => S₁.M.A.variety) i) P) = points := by
    funext i
    apply Additive.toMul.injective
    exact hP i
  refine ⟨Z,zgrp,zcomm,fin,P,H,f,r,v,sq,grp,comm,mon,hu,hv,?_,he⟩
  intro j
  have h := congrFun he j.val.2
  dsimp only at h
  rw [h]
  exact m j

#print axioms chainMilneSelection
end Q484.JointCrystal
