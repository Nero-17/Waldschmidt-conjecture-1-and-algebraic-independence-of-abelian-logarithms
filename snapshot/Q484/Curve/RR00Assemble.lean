import Q484.Curve.RR00All
import Q484.Curve.RR00Positive
import Q484.Curve.RR00Finite
import Q484.Curve.RR00Genus
import Q484.Curve.RR00Point

namespace Q484.Curve
open CategoryTheory AlgebraicGeometry Q484.Geometry Module
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 4000000

theorem rr00Assemble {k : Type} [Field k] [IsAlgClosed k]
    (C : Over (Spec (.of k))) [IsProper C.hom] [IsIntegral C.left]
    [Algebra k C.left.functionField]
    [∀ x : (fieldSource k ⟶ C), IsDiscreteValuationRing (stollStalk C x)]
    [∀ x : (fieldSource k ⟶ C), IsScalarTower k (stollStalk C x) C.left.functionField]
    (hxC : topologicalKrullDim C.left ≤ 1)
    (π : ∀ x : (fieldSource k ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
    (o : fieldSource k ⟶ C)
    (R : (fieldSource k ⟶ C) →₀ ℤ) (g : ℕ) (hg : 0 < g)
    (eff : ∀ d : (fieldSource k ⟶ C) →₀ ℤ, (∀ x, 0 ≤ d x) →
      (finrank k (stollSections C π irr d) : ℤ) - finrank k (stollSections C π irr (R-d)) =
        stollDegree d + 1 - (g : ℤ)) :
    finrank k (stollSections C π irr 0) = 1 ∧
    ∀ d, (finrank k (stollSections C π irr d) : ℤ) - finrank k (stollSections C π irr (R-d)) =
        stollDegree d + 1 - (g : ℤ) := by
  let l := fun d => finrank k (stollSections C π irr d)
  have finite : ∀ d, Module.Finite k (stollSections C π irr d) := by
    apply rr00Finite C π irr o (g : ℤ)
    intro d hd
    have h := eff d hd
    omega
  letI := finite 0
  have constants := rr00GenusOfFinite C π irr
  have step : ∀ d x, l (d + Finsupp.single x 1) ≤ l d + 1 := by
    intro d x
    letI := finite d
    exact rr00Point C π irr d x
  have weak := rr00Weak l R g eff step
  exact ⟨constants, rr00All l R g hg constants
    (rr00Positive C hxC π irr R g weak eff) eff step⟩

#print axioms rr00Assemble
end Q484.Curve
