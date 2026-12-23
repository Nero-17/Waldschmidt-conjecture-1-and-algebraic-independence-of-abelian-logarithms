import JMapSevenN7GraphZeroFibreIdeal
import JMapSevenN7GraphUnitLeg
import JMapSevenN7AffineQuotientPullback

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.Projection.N7AffineQuotient
open scoped CategoryTheory.MonObj
namespace Q484.AddGraph
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

theorem n7GraphUnitQuotientLeg {I K : Type} [Field K]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K)
    [IsClosedImmersion e] (he : e ≫ projection I K = A.variety.hom)
    (a : Fin 3 → I) (D : Standard A e a)
    (hz : (1 : Over.mk (fieldSpecMap K K) ⟶ A.variety).left
      (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K (a 1)) :
    let z : Over.mk (fieldSpecMap K K) ⟶ A.variety := 1
    let φ := ambientEval _ z hz
    let y₀ := fun k => φ (ratios A e a 1 k)
    let J := Ideal.span (Set.range (fun k => D.coord (ratios A e a) (1,k) -
      algebraMap K Γ(D.T.left, ⊤) (y₀ k)))
    letI : IsAffine D.T.left := D.affine
    let q := immersion D.T.left J
    y₀ (a 1) = 1 ∧
    IsPullback q (q ≫ D.T.hom) ((D.p 1).left ≫ (chartMap A e a 1).left) z.left ∧
    q ≫ (D.p 2).left ≫ (chartMap A e a 2).left =
      q ≫ (D.p 0).left ≫ (chartMap A e a 0).left := by
  intro z φ y₀ J q
  letI : IsAffine D.T.left := D.affine
  obtain ⟨diag,test⟩ := n7GraphZeroFibreIdeal A e he a D hz
  obtain ⟨ret,mono⟩ := n7GraphUnitMono A
  letI : Mono z.left := mono
  let f := (D.p 1).left ≫ (chartMap A e a 1).left
  have base : f ≫ A.variety.hom = D.T.hom := Over.w (D.p 1 ≫ chartMap A e a 1)
  have unique {S : Scheme} (u : S ⟶ D.T.left) (v : S ⟶ Spec (.of K))
      (h : u ≫ f = v ≫ z.left) : u ≫ D.T.hom = v := by
    calc
      _ = (u ≫ f) ≫ A.variety.hom := by rw [Category.assoc,base]
      _ = (v ≫ z.left) ≫ A.variety.hom := by rw [h]
      _ = v := (Category.assoc _ _ _).trans
        ((congrArg (fun k : Spec (.of K) ⟶ Spec (.of K) => v ≫ k) ret).trans (Category.comp_id v))
  obtain ⟨t,ht⟩ := pullbackOfKernel D.T.left J f z.left (by
    intro S u
    let b : Over.mk (u ≫ D.T.hom) ⟶ D.T := Over.homMk u rfl
    have crit : u ≫ f = (u ≫ D.T.hom) ≫ z.left ↔ J ≤ RingHom.ker u.appTop.hom :=
      test _ b
    constructor
    · exact fun h => ⟨u ≫ D.T.hom,crit.mpr h⟩
    · rintro ⟨v,h⟩
      apply crit.mp
      rw [unique u v h]
      exact h)
  have eq : q ≫ D.T.hom = t := unique q t ht.w
  let b : Over.mk (q ≫ D.T.hom) ⟶ D.T := Over.homMk q rfl
  refine ⟨diag,?_,n7GraphUnitLegScheme A e a D _ b ?_⟩
  · rw [eq]
    exact ht
  · change q ≫ f = (q ≫ D.T.hom) ≫ z.left
    rw [eq]
    exact ht.w

#print axioms n7GraphUnitQuotientLeg
end Q484.AddGraph
