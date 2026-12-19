import Q484.HeightFull.MarkedJointOrbitData
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open ComplexFactor

set_option quotPrecheck false
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  {A : AbelianVariety K} {G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ A.variety)
  (u : G ⟶ (∏ᶜ fun _ : I => A.variety)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I A.variety) (fibreTupleArrow π))
  [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => A.variety) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
  {D : Over (Spec (.of K))} [GrpObj D] [IsCommMonObj D]
  (E : VectorExtension A) (deg : E.degree = 1) (r : D ⟶ G) (s : D ⟶ ∏ᶜ fun _ : I => E.total)
  (joint : IsPullback r s u (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
  [IsMonHom r] [∀ i, IsMonHom (s ≫ Pi.π (fun _ : I => E.total) i)]
local notation "idx" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
local instance : IsMonHom E.projection := isMonHom_of_additive E.projection E.additive

include sq joint in
theorem markedJointProjection :
    ∀ i j, (r ≫ v ≫ Pi.π H (idx i j)) ≫ π (idx i j) =
      (s ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection := by
  intro i j
  have h := congrArg (fun f => f ≫ Pi.π (fun _ : PairIndex I => A.variety) (idx i j)) sq.w
  have g := congrArg (fun f => f ≫ Pi.π (fun _ : I => A.variety) i) joint.w
  simp only [fibreBaseArrow,fibreTupleArrow,Category.assoc,Pi.lift_comp_π] at h g
  simp only [Category.assoc]
  rw [← h]
  exact g

#print axioms markedJointProjection
end Q484.Height
