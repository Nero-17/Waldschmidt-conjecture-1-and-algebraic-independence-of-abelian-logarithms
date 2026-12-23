import Q484.Projection.ProjectiveChartEquiv
import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
import Mathlib.AlgebraicGeometry.Morphisms.Finite

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
namespace Q484.Projection.ProjectiveChart
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2400000

private def n6Indices (g : ℕ) :
    Fin g ≃ {k : Option (Fin g) // k ≠ none} where
  toFun j := ⟨some j, by simp⟩
  invFun k := k.val.get (by simp [Option.isSome_iff_ne_none, k.property])
  left_inv j := rfl
  right_inv k := by
    rcases k with ⟨_ | j, h⟩
    · exact (h rfl).elim
    · rfl

/-- The section identification fixes X₀=h and Xᵢ=sᵢ. Dominance is a separate
    refill obligation for the finite projection of the original variety. -/
theorem n6_fixed_ratio_fiber {g : ℕ} {K : Type} [Field K] {X : Scheme}
    (π : X ⟶ space (Option (Fin g)) K) [IsFinite π]
    [IsDominant π] [IsReduced (space (Option (Fin g)) K)] :
    let j := (none : Option (Fin g))
    let t := fun i : Fin g =>
      π.app (U K j) (sectionEquiv K j (ratio K j (some i)))
    ∃ q : MvPolynomial (Fin g) K →+* Γ(X, π ⁻¹ᵁ U K j),
      Function.Injective q ∧ q.Finite ∧
      (∀ i, q (MvPolynomial.X i) = t i) ∧
      ∀ (Ω : Type) [Field Ω] (y : Spec (.of Ω) ⟶ space (Option (Fin g)) K)
        (z : Spec (.of Ω)), Set.Finite (Set.preimage (pullback.snd π y) {z}) := by
  intro j t
  let e := (MvPolynomial.renameEquiv K (n6Indices g)).toRingEquiv.trans (chartEquiv K j)
  letI : IsSchemeTheoreticallyDominant π := .of_isDominant π
  refine ⟨(π.app (U K j)).hom.comp e.toRingHom,
    (π.app_injective _).comp e.injective,
    (π.finite_app _ (affine_U K j)).comp e.finite, ?_, ?_⟩
  · intro i
    change π.app (U K j) (chartEquiv K j
      (MvPolynomial.rename (n6Indices g) (MvPolynomial.X i))) = t i
    rw [MvPolynomial.rename_X, chartEquiv_X]
    rfl
  · intro Ω _ y z
    exact (pullback.snd π y).finite_preimage_singleton z
end Q484.Projection.ProjectiveChart
