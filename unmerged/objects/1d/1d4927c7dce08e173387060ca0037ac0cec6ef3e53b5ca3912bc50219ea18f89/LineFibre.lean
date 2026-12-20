import Q484.HeightFull.LineProduct
import Q484.Height.SchemeFibre

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Height

variable {K I : Type} [Field K] [LinearOrder I] [Fintype I]
    {B G : Over (Spec (.of K))} {S : PairIndex I → Over (Spec (.of K))}

local notation "Z" => (∏ᶜ fun _ : I => B)

set_option maxHeartbeats 1500000 in
theorem lineProduct_fibre (f : ∀ j, S j ⟶ B) (π : G ⟶ Z)
    (L : PairIndex I → Over (Z).left) (lp : ∀ j, Over.mk π.left ⟶ L j)
    (lf : IsLimit (Fan.mk (f := L) (Over.mk π.left) lp))
    (q : ∀ j, lineFactor Z (L j) ⟶ S j)
    (sq : ∀ j, IsPullback (lineProjection Z (L j)) (q j)
      (Pi.π (fun _ : I => B) j.val.1) (f j)) :
    ∃ v : G ⟶ ∏ᶜ S, IsPullback π v (fibreBaseArrow I B) (fibreTupleArrow f) ∧
      ∀ j, v ≫ Pi.π S j = lineComponent π (lp j) ≫ q j := by
  let v := Pi.lift (fun j => lineComponent π (lp j) ≫ q j)
  have hv (j : PairIndex I) : v ≫ Pi.π S j = lineComponent π (lp j) ≫ q j :=
    Pi.lift_comp_π _ _
  have hw : π ≫ fibreBaseArrow I B = v ≫ fibreTupleArrow f := by
    apply Pi.hom_ext
    intro j
    simp only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π]
    rw [← Category.assoc v,hv,Category.assoc,← (sq j).w,← Category.assoc,
      lineComponent_projection]
  refine ⟨v,?_,hv⟩
  have hl (s : PullbackCone (fibreBaseArrow I B) (fibreTupleArrow f)) :
      ∃ z : s.pt ⟶ G, z ≫ π = s.fst ∧ z ≫ v = s.snd := by
    have h (j : PairIndex I) : s.fst ≫ Pi.π (fun _ : I => B) j.val.1 =
        (s.snd ≫ Pi.π S j) ≫ f j := by
      simpa only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] using
        congrArg (fun a => a ≫ Pi.π (fun _ : PairIndex I => B) j) s.condition
    obtain ⟨z,hz,hcomp⟩ := lineProduct_lift π L lp lf s.fst
      (fun j => (sq j).lift _ _ (h j)) (fun j => (sq j).lift_fst _ _ _)
    refine ⟨z,hz,?_⟩
    apply Pi.hom_ext
    intro j
    rw [Category.assoc,hv,← Category.assoc,hcomp,(sq j).lift_snd]
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk hw (fun s => (hl s).choose)
    (fun s => (hl s).choose_spec.1) (fun s => (hl s).choose_spec.2) ?_)
  intro s m hm hn
  apply lineProduct_ext π L lp lf (hm.trans (hl s).choose_spec.1.symm)
  intro j
  apply (sq j).hom_ext
  · rw [Category.assoc,Category.assoc,lineComponent_projection,hm,(hl s).choose_spec.1]
  · rw [Category.assoc,Category.assoc,← hv,← Category.assoc,← Category.assoc,hn,
      (hl s).choose_spec.2]

end Q484.Height

