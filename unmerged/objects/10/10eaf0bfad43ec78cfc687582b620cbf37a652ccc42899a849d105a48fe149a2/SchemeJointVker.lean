import Q484.HeightComplex.SchemeJointSurj
import Q484.HeightComplex.RawVectorEquiv
import Q484.Geometry.MonHom
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj
namespace Q484.Height
open ComplexFactor
section jointInj
variable {K L I : Type} [Field K] [Field L] [Algebra K L] [LinearOrder I] [Fintype I]
  {B G : Over (Spec (.of K))} {H : PairIndex I → Over (Spec (.of K))}
  (π : ∀ j, H j ⟶ B)
  (u : G ⟶ (∏ᶜ fun _ : I => B)) (v : G ⟶ (∏ᶜ H))
  (sq : IsPullback u v (fibreBaseArrow I B) (fibreTupleArrow π))
  [GrpObj B] [IsCommMonObj B] [GrpObj G] [IsCommMonObj G]
  [∀ j, GrpObj (H j)] [∀ j, IsCommMonObj (H j)] [∀ j, IsMonHom (π j)]
  [∀ k, IsMonHom (u ≫ Pi.π (fun _ : I => B) k)] [∀ j, IsMonHom (v ≫ Pi.π H j)]
  {V D : Over (Spec (.of K))} [GrpObj V] [IsCommMonObj V] [GrpObj D] [IsCommMonObj D]
  (p : V ⟶ B) [IsMonHom p] (r : D ⟶ G) (s : D ⟶ ∏ᶜ fun _ : I => V)
  (joint : IsPullback r s u (Pi.lift fun i => Pi.π (fun _ : I => V) i ≫ p))
  [IsMonHom r] [∀ i, IsMonHom (s ≫ Pi.π (fun _ : I => V) i)]
local notation "X" => Over.mk (fieldSpecMap K L)
set_option quotPrecheck false
local notation "idx" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
set_option maxHeartbeats 1800000
include sq joint

theorem schemeJointInj (x y : schemePoints D X)
    (hv : ∀ i, mapFieldPoints (s ≫ Pi.π (fun _ : I => V) i) x =
      mapFieldPoints (s ≫ Pi.π (fun _ : I => V) i) y)
    (ht : ∀ i j, mapFieldPoints (r ≫ v ≫ Pi.π H (idx i j)) x =
      mapFieldPoints (r ≫ v ≫ Pi.π H (idx i j)) y) : x = y := by
  have hs : x.toMul ≫ s = y.toMul ≫ s := by
    apply Pi.hom_ext
    intro i
    rw [Category.assoc,Category.assoc]
    exact congrArg Additive.toMul (hv i)
  apply Additive.toMul.injective
  apply joint.hom_ext _ hs
  apply sq.hom_ext
  · rw [Category.assoc,Category.assoc,joint.w,← Category.assoc,← Category.assoc,hs]
  · apply Pi.hom_ext
    intro j
    simp only [Category.assoc]
    exact congrArg Additive.toMul (ht j.val.1 ⟨j.val.2,j.property⟩)
end jointInj

section jointKer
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
noncomputable def schemeJointVker (datum : MarkedProjectionData D A.variety L (upperMarks (I := I)))
    (hbase : datum.base = fun z i => E.project _ (mapFieldPoints (s ≫ Pi.π (fun _ : I => E.total) i) z)) :
    datum.rawVectorKernel (fun i j => r ≫ v ≫ Pi.π H (idx i j)) ≃+ (I → L) := by
  refine datum.rawVectorEquiv E deg (fun i => s ≫ Pi.π (fun _ : I => E.total) i)
    (fun i j => r ≫ v ≫ Pi.π H (idx i j)) hbase
    (schemeJointInj π u v sq E.projection r s joint) ?_
  intro a ha
  obtain ⟨x,_,ht,hv⟩ := schemeJointSurj (L:=L) π u v sq E.projection r s joint
    (fun _ => 0) (fun _ _ => 0) a (fun _ _ => map_zero _) ha
  exact ⟨x,hv,ht⟩
#print axioms schemeJointVker
end jointKer
end Q484.Height

