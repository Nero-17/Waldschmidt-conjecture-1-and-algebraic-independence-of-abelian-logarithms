import Q484.HeightFull.GoodLineDiagonal
import Q484.HeightFull.TorusProduct

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.Height
open IntegralTorus
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2200000
variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {G B : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}
    (f : ∀ j, S j ⟶ B) [GrpObj B]
    [GrpObj (∏ᶜ fun _ : I => B)] [∀ i, IsMonHom (Pi.π (fun _ : I => B) i)]
    (arrow : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ S))
    (sq : IsPullback arrow v (fibreBaseArrow I B) (fibreTupleArrow f))
    (incl : ∀ j, schemeTorus K Unit ⟶ S j)
    (kernel₁ : ∀ j, IsPullback (incl j) (lineBase _) (f j) 1)
    (c : schemeTorus K (PairIndex I) ⟶ G)
    (hc : c ≫ arrow = lineBase _ ≫ 1)
    (hv : ∀ j, c ≫ v ≫ Pi.π S j = torusProjection K (PairIndex I) j ≫ incl j)

include sq kernel₁ hc hv in
theorem actionSpreadKernel : IsPullback c (lineBase _) arrow 1 := by
  let zero : Over.mk (𝟙 (Spec (.of K))) ⟶ (∏ᶜ fun _ : I => B) := 1
  have hw (s : PullbackCone arrow zero) (j : PairIndex I) :
      (s.fst ≫ v ≫ Pi.π S j) ≫ f j = s.snd ≫ (1 : Over.mk (𝟙 _) ⟶ B) := by
    have h : v ≫ Pi.π S j ≫ f j = arrow ≫ Pi.π (fun _ : I => B) j.val.1 := by
      simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] using
        congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => B) j) sq.w.symm
    rw [Category.assoc,Category.assoc,h,← Category.assoc,s.condition,Category.assoc]
    unfold zero
    rw [MonObj.one_comp]
  let u (s : PullbackCone arrow zero) (j : PairIndex I) :=
    (kernel₁ j).lift _ _ (hw s j)
  have hu (s : PullbackCone arrow zero) (j : PairIndex I) :
      u s j ≫ incl j = s.fst ≫ v ≫ Pi.π S j := (kernel₁ j).lift_fst _ _ _
  let lift (s : PullbackCone arrow zero) := Fan.IsLimit.lift (torusFan K (PairIndex I)) (u s)
  have fac (s : PullbackCone arrow zero) (j : PairIndex I) :
      lift s ≫ torusProjection K (PairIndex I) j = u s j :=
    Fan.IsLimit.fac (torusFan K (PairIndex I)) (u s) j
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hc lift ?_ (fun _ => lineBase_unique _ _) ?_)
  · intro s
    apply sq.hom_ext
    · rw [Category.assoc,hc,← Category.assoc,lineBase_unique (lift s ≫ lineBase (schemeTorus K (PairIndex I))) s.snd,s.condition]
    · apply Pi.hom_ext
      intro j
      rw [Category.assoc,Category.assoc,hv,← Category.assoc,fac,hu,Category.assoc]
  · intro s m hm _
    apply (torusFan K (PairIndex I)).hom_ext
    rintro ⟨j⟩
    change m ≫ torusProjection K (PairIndex I) j = lift s ≫ torusProjection K (PairIndex I) j
    apply (kernel₁ j).hom_ext
    · rw [fac,hu,Category.assoc,← hv,← Category.assoc,hm]
    · exact lineBase_unique _ _

#print axioms actionSpreadKernel
end Q484.Height

