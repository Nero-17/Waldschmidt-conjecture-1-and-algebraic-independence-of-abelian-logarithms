import Q484.HeightComplex.SchemeJointVker
import Q484.HeightComplex.SchemeJointProject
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

include sq joint deg in
theorem markedJointOrbitData (datum : MarkedProjectionData D A.variety L (upperMarks (I := I)))
    (hbase : datum.base = fun z i => E.project _ (mapFieldPoints (s ≫ Pi.π (fun _ : I => E.total) i) z)) :
    Nonempty (datum.rawVectorKernel (fun i j => r ≫ v ≫ Pi.π H (idx i j)) ≃+ (I → L)) ∧
    ∀ (a : I → schemePoints A.variety (Over.mk (fieldSpecMap K L)))
        (b : ∀ i j, schemePoints (H (idx i j)) (Over.mk (fieldSpecMap K L))),
      (∀ i j, mapFieldPoints (π (idx i j)) (b i j) = a i) →
      ∃ x, (∀ i, datum.base x i = a i) ∧ ∀ i j, mapFieldPoints (r ≫ v ≫ Pi.π H (idx i j)) x = b i j := by
  refine ⟨⟨schemeJointVker π u v sq E deg r s joint datum hbase⟩,?_⟩
  intro a b hb
  obtain ⟨x,hx,ht⟩ := schemeJointVsur π u v sq E.projection r s joint (schemeJointProject E) a b hb
  refine ⟨x,?_,ht⟩
  intro i
  rw [hbase]
  apply Eq.trans _ (hx i)
  apply Additive.toMul.injective
  change (x.toMul ≫ s ≫ Pi.π (fun _ : I => E.total) i) ≫ E.projection =
    x.toMul ≫ r ≫ u ≫ Pi.π (fun _ : I => A.variety) i
  rw [← Category.assoc r u, joint.w,Category.assoc,Pi.lift_comp_π,Category.assoc,Category.assoc]

#print axioms markedJointOrbitData
end Q484.Height
