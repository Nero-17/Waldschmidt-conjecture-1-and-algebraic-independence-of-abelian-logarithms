import JVHeightRatio

open CategoryTheory AlgebraicGeometry MvPolynomial
namespace Q484.Projection.ProjectiveChart
noncomputable section

attribute [local instance] MvPolynomial.weightedGradedAlgebra

variable {ι : Type} (K : Type) [Field K] (i : ι)

theorem jvGenerated_of_surjective
    (hs : Function.Surjective (jtChartMap K i)) :
    jvGenerated K i := by
  unfold jvGenerated
  apply top_unique
  intro x hx
  clear hx
  obtain ⟨p, rfl⟩ := hs x
  induction p using MvPolynomial.induction_on with
  | C c =>
    rw [jtChartMap, eval₂Hom_C]
    exact Subring.subset_closure (Or.inl ⟨c, rfl⟩)
  | add p q hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul_X p j hp =>
    rw [map_mul, jtChartMap_X]
    exact mul_mem hp (Subring.subset_closure (Or.inr ⟨j, rfl⟩))

def jvChartEquiv_of_surjective
    (hs : Function.Surjective (jtChartMap K i)) :
    MvPolynomial {j : ι // j ≠ i} K ≃+* chartRing K i :=
  jvChartEquiv K i (jvGenerated_of_surjective K i hs)

open Q484.Height.SegreChart

theorem jvLocalClosed_of_surjective {I J : Type} [DecidableEq I] [DecidableEq J]
    (a : I) (b : J) (hs : Function.Surjective (jtChartMap K (a,b))) :
    ∃ g : Spec (.of (MvPolynomial ({u : I // u ≠ a} ⊕ {v : J // v ≠ b}) K)) ⟶
      (U K (a,b) : Scheme), IsClosedImmersion g ∧
      g ≫ (standardChartIso K (a,b)).hom = chartSpec K a b ≫
        Spec.map (CommRingCat.ofHom
          (jvChartEquiv_of_surjective K (a,b) hs).symm.toRingHom) :=
  jvLocalClosed K a b (jvGenerated_of_surjective K (a,b) hs)

end
end Q484.Projection.ProjectiveChart
