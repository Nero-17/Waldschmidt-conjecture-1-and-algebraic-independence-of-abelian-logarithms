import JMapSevenN7GraphTestCoord
import JMapSevenN7GraphUnitQuotientLeg
import JMapSevenN7AffineQuotientFactor
import Q484.Projection.VeroneseTransition

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Local
open Q484.Projection.ProjectiveChart Q484.Projection.N7AffineQuotient
open scoped CategoryTheory.MonObj
namespace Q484.AddGraph
attribute [local instance] sectionAlgebra
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option maxHeartbeats 4200000
set_option backward.isDefEq.respectTransparency false

open Q484.Projection.Veronese

theorem n7GraphTestTransitions {I K : Type} [Field K]
    (A : AbelianVariety K) (e : A.variety.left ⟶ space I K) [IsClosedImmersion e]
    (a : Fin 3 → I) (D : Standard A e a) {S : Scheme.{0}} (u : S ⟶ D.T.left)
    (legs : u ≫ (D.p 2).left ≫ (chartMap A e a 2).left =
      u ≫ (D.p 0).left ≫ (chartMap A e a 0).left) :
    let X := fun k => u.appTop (D.coord (ratios A e a) (0,k))
    let Z := fun k => u.appTop (D.coord (ratios A e a) (2,k))
    X (a 2) * Z (a 0) = 1 ∧
      (∀ k, X (a 2) * Z k = X k) ∧ ∀ k, Z (a 0) * X k = Z k := by
  have eq := congrArg (fun p : S ⟶ A.variety.left => p ≫ e) legs
  simp only [Category.assoc] at eq
  have right := Q484.PackSeven.n7GraphTestCoord A e a D u 2
  simp only [eq] at right
  obtain ⟨h₀,hX⟩ := Q484.PackSeven.n7GraphTestCoord A e a D u 0
  obtain ⟨h₂,hZ⟩ := right
  dsimp only
  constructor
  · rw [hX, hZ, coord_transition, coord_self]
  constructor
  · intro k
    rw [hX, hZ, hX, coord_transition]
  · intro k
    rw [hZ, hX, hZ, coord_transition]

private theorem n7DescendTransitions {R T I : Type} [CommRing R] [CommRing T]
    (f : R →+* T) (hf : Function.Injective f)
    (X Z : I → R) (x z : I → T) (i j : I)
    (hx : ∀ k, f (X k) = x k) (hz : ∀ k, f (Z k) = z k)
    (one : x j * z i = 1) (left : ∀ k, x j * z k = x k)
    (right : ∀ k, z i * x k = z k) :
    X j * Z i = 1 ∧ IsUnit (X j) ∧ IsUnit (Z i) ∧
      (∀ k, X j * Z k = X k) ∧ ∀ k, Z i * X k = Z k := by
  have unit : X j * Z i = 1 := hf (by rw [map_mul, hx, hz, one, map_one])
  have rev : Z i * X j = 1 := (mul_comm _ _).trans unit
  refine ⟨unit, ⟨⟨_,_,unit,rev⟩,rfl⟩, ⟨⟨_,_,rev,unit⟩,rfl⟩, ?_, ?_⟩
  · intro k
    exact hf (by rw [map_mul, hx, hz, left, hx])
  · intro k
    exact hf (by rw [map_mul, hz, hx, right, hz])

theorem n7GraphQuotientUnits {I K : Type} [Field K]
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
      q ≫ (D.p 0).left ≫ (chartMap A e a 0).left ∧
    let X := fun k => Ideal.Quotient.mk J (D.coord (ratios A e a) (0,k))
    let Z := fun k => Ideal.Quotient.mk J (D.coord (ratios A e a) (2,k))
    X (a 2) * Z (a 0) = 1 ∧ IsUnit (X (a 2)) ∧ IsUnit (Z (a 0)) ∧
      (∀ k, X (a 2) * Z k = X k) ∧ ∀ k, Z (a 0) * X k = Z k := by
  intro z φ y₀ J q
  letI : IsAffine D.T.left := D.affine
  obtain ⟨diag,pb,legs⟩ := n7GraphUnitQuotientLeg A e he a D hz
  refine ⟨diag,pb,legs,?_⟩
  intro X Z
  obtain ⟨one,left,right⟩ := n7GraphTestTransitions A e a D q legs
  let r := (Scheme.ΓSpecIso (.of (Γ(D.T.left, ⊤) ⧸ J))).inv
  have inj : Function.Injective r := (ConcreteCategory.bijective_of_isIso r).1
  have mapQ (x : Γ(D.T.left, ⊤)) : r (Ideal.Quotient.mk J x) = q.appTop x :=
    ConcreteCategory.congr_hom (globalMap D.T.left J).symm x
  exact n7DescendTransitions r.hom inj X Z
    (fun k => q.appTop (D.coord (ratios A e a) (0,k)))
    (fun k => q.appTop (D.coord (ratios A e a) (2,k)))
    (a 0) (a 2)
    (fun k => mapQ (D.coord (ratios A e a) (0,k)))
    (fun k => mapQ (D.coord (ratios A e a) (2,k)))
    one left right

#print axioms n7GraphTestTransitions
#print axioms n7GraphQuotientUnits
end Q484.AddGraph
