import Q484.Height.ColumnLinear

namespace Q484.Height

theorem rankStopProjection {I Γ Z Z₀ : Type} [LinearOrder I] [Group Γ]
    [AddCommGroup Z] [AddCommGroup Z₀] [DistribMulAction Γ Z] [DistribMulAction Γ Z₀]
    (N : ℕ) [NeZero N] (r : Z →+ Z₀) (equiv : ∀ (g : Γ) x, r (g • x) = g • r x)
    (e : killedBy N Z ≃+ killedBy N Z₀) (he : ∀ x, e x = torsionProjection N r x)
    (P Q : Z) (hQ : N • Q = P) (fixed : ∀ g : Γ, g • P = P)
    (P₀ : Z₀) (hQ₀ : N • r Q = P₀) (fixed₀ : ∀ g : Γ, g • P₀ = P₀)
    (basis : killedBy N Z ≃+ TorsionCoords I N) :
    columnLinear N P Q hQ fixed basis =
      columnLinear N P₀ (r Q) hQ₀ fixed₀ (e.symm.trans basis) := by
  apply MonoidHom.ext
  intro g
  apply LinearEquiv.ext
  intro x
  have ht (y : killedBy N Z) : e (torsionTranslate N g y) = torsionTranslate N g (e y) := by
    rw [he, he]
    exact Subtype.ext (equiv g y.val)
  have hc : e (divisionCocycle N P Q hQ fixed g) =
      divisionCocycle N P₀ (r Q) hQ₀ fixed₀ g := by
    rw [he]
    apply Subtype.ext
    change r (g • Q - Q) = g • r Q - r Q
    rw [map_sub, equiv]
  rw [columnLinear_apply, columnLinear_apply, column_formula, column_formula]
  change (_, basis (torsionTranslate N g (basis.symm x.2)) +
    x.1 • basis (divisionCocycle N P Q hQ fixed g)) =
    (x.1, basis (e.symm (torsionTranslate N g (e (basis.symm x.2)))) +
      x.1 • basis (e.symm (divisionCocycle N P₀ (r Q) hQ₀ fixed₀ g)))
  rw [← ht, ← hc, e.symm_apply_apply, e.symm_apply_apply]

#print axioms rankStopProjection
end Q484.Height
