import Q484.Projection.RatioOpen
import Q484.Projection.Finite
import Q484.Projection.GGKFractions

open CategoryTheory AlgebraicGeometry
namespace Q484.Projection
open ProjectiveChart
attribute [local instance] MvPolynomial.weightedGradedAlgebra
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000

/-- A single power clears the fixed family on every inverse chart. -/
theorem n6CommonInverseRepresentatives {K : Type} [Field K] {g : ℕ} {X : Scheme.{0}}
    (π : X ⟶ space (Option (Fin g)) K) [IsFinite π]
    {J : Type} [Finite J] (w : J → Γ(X, π ⁻¹ᵁ U K none)) :
    let W := fun j : Option (Fin g) => π ⁻¹ᵁ U K j
    let r := fun j : Option (Fin g) => π.app (U K j) (sectionEquiv K j (ratio K j none))
    ∃ a : ℕ, ∀ j : Option (Fin g),
      ∃ (u : J → Γ(X, W j)) (h : X.basicOpen (r j) ≤ W none),
        X.basicOpen (r j) = W j ⊓ W none ∧
        ∀ i, X.presheaf.map (homOfLE (X.basicOpen_le (r j))).op (u i) =
          X.presheaf.map (homOfLE (X.basicOpen_le (r j))).op ((r j)^a) *
            X.presheaf.map (homOfLE h).op (w i) := by
  classical
  intro W r
  have locus (j : Option (Fin g)) : X.basicOpen (r j) = W j ⊓ W none := by
    unfold r W
    rw [← Scheme.preimage_basicOpen,ratio_basicOpen,Scheme.Hom.preimage_inf]
  have sub (j : Option (Fin g)) : X.basicOpen (r j) ≤ W none :=
    (locus j).le.trans inf_le_right
  have aff (j : Option (Fin g)) : IsAffineOpen (W j) :=
    (finiteAffine π (U K j) (affine_U K j)).1
  choose n v hv using fun j => ggk_fractions (aff j) (r j) (sub j) w
  let a := Finset.univ.sup n
  refine ⟨a,fun j => ⟨fun i => (r j)^(a-n j) * v j i,sub j,locus j,?_⟩⟩
  intro i
  have hj : n j ≤ a := Finset.le_sup (f := n) (Finset.mem_univ j)
  rw [map_mul,hv j i,← mul_assoc,← map_mul,← pow_add,Nat.sub_add_cancel hj]

#print axioms n6CommonInverseRepresentatives
end Q484.Projection
