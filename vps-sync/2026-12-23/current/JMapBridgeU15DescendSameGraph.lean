import Mathlib

namespace Q484.Crystal

/- U15comm, lines 2782–84. Call u15DescendSameGraph on the actual residual
curve D and its four graph polynomials Ubar. Use the period argument to
discharge h₁,h₂,h₃,h₄,h₆ and hU for that very subfield k. Substitute the
two map identities before comparing residual graphs. The number field and
local field realizations of k still have to be supplied at the call site. -/
theorem u15DescendSameGraph {Ω : Type*} [Field Ω]
    (D : WeierstrassCurve Ω) (Ubar : Bool × Bool → MvPolynomial Bool Ω)
    (k : Subfield Ω) (h₁ : D.a₁ ∈ k) (h₂ : D.a₂ ∈ k)
    (h₃ : D.a₃ ∈ k) (h₄ : D.a₄ ∈ k) (h₆ : D.a₆ ∈ k)
    (hU : ∀ j e, (Ubar j).coeff e ∈ k) :
    ∃ (V : WeierstrassCurve k) (U : Bool × Bool → MvPolynomial Bool k),
      V.map k.subtype = D ∧
      (∀ j, MvPolynomial.map k.subtype (U j) = Ubar j) ∧
      (∀ j, (U j).support = (Ubar j).support) ∧
      ∀ j e, k.subtype ((U j).coeff e) = (Ubar j).coeff e := by
  classical
  let V : WeierstrassCurve k :=
    ⟨⟨D.a₁,h₁⟩,⟨D.a₂,h₂⟩,⟨D.a₃,h₃⟩,⟨D.a₄,h₄⟩,⟨D.a₆,h₆⟩⟩
  let U : Bool × Bool → MvPolynomial Bool k := fun j =>
    ∑ e ∈ (Ubar j).support, MvPolynomial.monomial e (⟨(Ubar j).coeff e,hU j e⟩ : k)
  have back (j) : MvPolynomial.map k.subtype (U j) = Ubar j := by
    unfold U
    rw [map_sum]
    simp only [MvPolynomial.map_monomial]
    exact (MvPolynomial.as_sum (Ubar j)).symm
  refine ⟨V,U,rfl,back,?_,?_⟩
  · intro j
    exact (MvPolynomial.support_map_of_injective (U j) k.subtype.injective).symm.trans
      (congrArg MvPolynomial.support (back j))
  · intro j e
    rw [← MvPolynomial.coeff_map, back]

#print axioms u15DescendSameGraph
end Q484.Crystal
