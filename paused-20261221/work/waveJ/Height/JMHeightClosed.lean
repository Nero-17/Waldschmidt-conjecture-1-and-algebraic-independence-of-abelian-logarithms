import JLHeightRing

namespace Q484.Height.SegreChart

open CategoryTheory AlgebraicGeometry

variable {I J : Type} (K : Type) [Field K] (a : I) (b : J)
  [DecidableEq I] [DecidableEq J]

noncomputable def chartSpec :
    Spec (.of (MvPolynomial ({i : I // i ≠ a} ⊕ {j : J // j ≠ b}) K)) ⟶
      Spec (.of (MvPolynomial {ij : I × J // ij ≠ (a,b)} K)) :=
  Spec.map (CommRingCat.ofHom (chartMap K a b).toRingHom)

instance chartSpec_closed : IsClosedImmersion (chartSpec K a b) :=
  IsClosedImmersion.spec_of_surjective
    (CommRingCat.ofHom (chartMap K a b).toRingHom) (chartMap_surjective K a b)

#print axioms chartSpec_closed
end Q484.Height.SegreChart
