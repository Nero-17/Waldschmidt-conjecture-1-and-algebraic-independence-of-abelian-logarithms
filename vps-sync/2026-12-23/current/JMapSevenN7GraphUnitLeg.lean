import Q484.AddGraph.Standard

open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart
open scoped CategoryTheory.MonObj

namespace Q484.AddGraph
attribute [local instance] sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

variable {I K : Type} [Field K] (A : AbelianVariety K)

private theorem n7SelfBase : fieldSpecMap K K = 𝟙 (Spec (.of K)) := by
  change Spec.map (𝟙 (CommRingCat.of K)) = _
  rw [Spec.map_id]

/-- The unit used by the coordinate evaluation is a section as a scheme map. -/
theorem n7GraphUnitMono :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    z.left ≫ A.variety.hom = 𝟙 (Spec (.of K)) ∧ Mono z.left := by
  intro z
  have ret : z.left ≫ A.variety.hom = 𝟙 (Spec (.of K)) :=
    (Over.w z).trans n7SelfBase
  refine ⟨ret,⟨?_⟩⟩
  intro T f g h
  have eq := congrArg (fun k : T ⟶ A.variety.left => k ≫ A.variety.hom) h
  have cancel (v : T ⟶ (Over.mk (fieldSpecMap K K)).left) :
      (v ≫ z.left) ≫ A.variety.hom = v := by
    exact (Category.assoc v z.left A.variety.hom).trans
      ((congrArg (fun a : (Over.mk (fieldSpecMap K K)).left ⟶ Spec (.of K) => v ≫ a)
        ret).trans (Category.comp_id v))
  exact (cancel f).symm.trans (eq.trans (cancel g))

/-- This identifies the scheme equality in the kernel criterion with the
unit in the group of test maps, without reducing the test scheme. -/
theorem n7GraphUnitTest (S : Over (Spec (.of K))) (y : S ⟶ A.variety) :
    y.left = S.hom ≫ (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left ↔ y = 1 := by
  let t : S ⟶ Over.mk (fieldSpecMap K K) := Over.homMk S.hom (by
    change S.hom ≫ fieldSpecMap K K = S.hom
    rw [n7SelfBase, Category.comp_id])
  have unit : t ≫ (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety) = 1 :=
    by rw [MonObj.comp_one]
  constructor
  · intro h
    exact (Over.OverMorphism.ext (f := y) (g := t ≫ (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety)) h).trans unit
  · intro h
    exact congrArg (fun k : S ⟶ A.variety => k.left) (h.trans unit.symm)

variable (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (a : Fin 3 → I) (D : Standard A e a)

theorem n7GraphUnitLeg (S : Over (Spec (.of K))) (u : S ⟶ D.T)
    (h : u ≫ D.p 1 ≫ chartMap A e a 1 = 1) :
    u ≫ D.p 2 ≫ chartMap A e a 2 = u ≫ D.p 0 ≫ chartMap A e a 0 := by
  have law : (D.p 0 ≫ chartMap A e a 0) * (D.p 1 ≫ chartMap A e a 1) =
      D.p 2 ≫ chartMap A e a 2 := by
    have eq := D.eqn
    rw [MonObj.comp_mul] at eq
    simpa only [Model.p, Category.assoc] using eq
  rw [← law, MonObj.comp_mul, h, mul_one]

theorem n7GraphUnitLegScheme (S : Over (Spec (.of K))) (u : S ⟶ D.T)
    (h : u.left ≫ (D.p 1).left ≫ (chartMap A e a 1).left =
      S.hom ≫ (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left) :
    u.left ≫ (D.p 2).left ≫ (chartMap A e a 2).left =
      u.left ≫ (D.p 0).left ≫ (chartMap A e a 0).left :=
  congrArg (fun k : S ⟶ A.variety => k.left)
    (n7GraphUnitLeg A e a D S u
      ((n7GraphUnitTest A S (u ≫ D.p 1 ≫ chartMap A e a 1)).mp h))

#print axioms n7GraphUnitMono
#print axioms n7GraphUnitTest
#print axioms n7GraphUnitLeg
#print axioms n7GraphUnitLegScheme
end Q484.AddGraph
