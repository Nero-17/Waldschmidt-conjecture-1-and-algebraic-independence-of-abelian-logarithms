import JMapSevenN6ActualSectionProjection
import Q484.Projection.Combine

open CategoryTheory AlgebraicGeometry Q484.Geometry
namespace Q484.Projection
open ProjectiveChart
noncomputable section
open scoped Classical
attribute [local instance] FractionRing.liftAlgebra
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 30000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false

set_option synthInstance.maxSize 4096


private theorem n6BoundsSeparable (R B : Type) [CommRing R] [IsDomain R] [CharZero R]
    [CommRing B] [IsDomain B] [Algebra R B] [FaithfulSMul R B] [Module.Finite R B] :
    Algebra.IsSeparable (FractionRing R) (FractionRing B) := by
  have : FiniteDimensional (FractionRing R) (FractionRing B) := (fractionTower R B).2.2
  infer_instance

private theorem n6BoundsNormal (K H : Type) [Field K] :
    IsIntegrallyClosed (MvPolynomial H K) := UniqueFactorizationMonoid.instIsIntegrallyClosed

/-- All data are for the specified polynomial map, including the algebra on the
fraction field. In particular the basis is an input, not selected afresh. -/
def N6BoundsOver {K H B I : Type} [Field K] [Fintype I] [CommRing B] [IsDomain B]
    [Algebra K B] (q : MvPolynomial H K →+* B) (z : I → B) : Prop :=
  letI := q.toAlgebra
  ∀ [FaithfulSMul (MvPolynomial H K) B] [Module.Finite (MvPolynomial H K) B]
    (m : ℕ) (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing B))
    (w : Fin m → B) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K)) (δ : B),
    (∀ l, algebraMap B (FractionRing B) (w l) = b l) →
    (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A =
      Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b →
    q A.det = δ →
    SectionBounds K z (fun l => q (MvPolynomial.X l)) w δ

private theorem n6BoundsFixed {K H B I : Type} [Field K] [CharZero K]
    [Fintype H] [Fintype I] [CommRing B] [IsDomain B] [Algebra K B]
    (q : MvPolynomial H K →+* B) (z : I → B)
    (hc : ∀ r : K, q (MvPolynomial.C r) = algebraMap K B r) :
    N6BoundsOver q z := by
  letI := q.toAlgebra
  change ∀ [FaithfulSMul (MvPolynomial H K) B] [Module.Finite (MvPolynomial H K) B]
    (m : ℕ) (b : Module.Basis (Fin m) (FractionRing (MvPolynomial H K)) (FractionRing B))
    (w : Fin m → B) (A : Matrix (Fin m) (Fin m) (MvPolynomial H K)) (δ : B),
    (∀ l, algebraMap B (FractionRing B) (w l) = b l) →
    (algebraMap (MvPolynomial H K) (FractionRing (MvPolynomial H K))).mapMatrix A =
      Algebra.traceMatrix (FractionRing (MvPolynomial H K)) b →
    q A.det = δ →
    SectionBounds K z (fun l => q (MvPolynomial.X l)) w δ
  intro faith finite m b w A δ hb hA hδ
  have tower : IsScalarTower K (MvPolynomial H K) B :=
    IsScalarTower.of_algebraMap_eq fun r => (hc r).symm
  have : IsScalarTower (MvPolynomial H K) B (FractionRing B) :=
    (fractionTower (MvPolynomial H K) B).1
  have : IsScalarTower (MvPolynomial H K)
      (FractionRing (MvPolynomial H K)) (FractionRing B) :=
    (fractionTower (MvPolynomial H K) B).2.1
  have : FiniteDimensional (FractionRing (MvPolynomial H K)) (FractionRing B) :=
    (fractionTower (MvPolynomial H K) B).2.2
  have : Algebra.IsSeparable (FractionRing (MvPolynomial H K)) (FractionRing B) :=
    n6BoundsSeparable (MvPolynomial H K) B
  have : IsIntegrallyClosed (MvPolynomial H K) := n6BoundsNormal K H
  subst δ
  intro complexAlgebra
  exact (combine_chart (F := K) (B := B) (σ := H) (ι := Fin m)
    (K := FractionRing (MvPolynomial H K)) (L := FractionRing B) z b w hb A hA).2

attribute [local instance] MvPolynomial.weightedGradedAlgebra sectionAlgebra
set_option backward.defeqAttrib.useBackward true

private theorem n6BoundsScalar {K J : Type} [Field K] (Y : Over (Spec (.of K)))
    (π : Y.left ⟶ space J K) (base : π ≫ projection J K = Y.hom)
    (j : J) (aff : IsAffineOpen (π ⁻¹ᵁ U K j)) (r : K) :
    (π.app (U K j)).hom (chartEquiv K j (MvPolynomial.C r)) =
      algebraMap K Γ(Y.left,π ⁻¹ᵁ U K j) r := by
  have sq := IsAffineOpen.SpecMap_appLE_fromSpec π (affine_U K j) aff le_rfl
  rw [Scheme.Hom.appLE_eq_app] at sq
  have scalars : CommRingCat.ofHom ((chartEquiv K j).toRingHom.comp MvPolynomial.C) ≫
      π.app (U K j) = CommRingCat.ofHom (algebraMap K Γ(Y.left,π ⁻¹ᵁ U K j)) := by
    apply Spec.map_injective
    rw [Spec.map_comp,← chart_projection,← Category.assoc (affine_U K j).isoSpec.inv]
    change Spec.map (π.app (U K j)) ≫ (affine_U K j).fromSpec ≫ projection J K = _
    rw [← Category.assoc (Spec.map (π.app (U K j))),sq,Category.assoc,base]
    exact sectionAlgebra_fromSpec (A := Y) _ aff
  exact DFunLike.congr_fun (congrArg CommRingCat.Hom.hom scalars) r

/-- The norm hypothesis is that of BoundAt on the original section algebra.
The trace basis, determinant and all frame coordinates precede the complex embedding. -/
theorem n6ActualSectionBounds {K I : Type} [Field K] [CharZero K] [Fintype I] {g : ℕ}
    (Y : Over (Spec (.of K))) [IsIntegral Y.left]
    (π : Y.left ⟶ space (Option (Fin g)) K)
    [Nonempty (π ⁻¹ᵁ U K (none : Option (Fin g)))]
    (base : π ≫ projection (Option (Fin g)) K = Y.hom)
    (L : Y.left.Modules) (t : I → Γ(L,⊤)) (i : I) :
    let j : Option (Fin g) := none
    let W := π ⁻¹ᵁ U K j
    let q := (π.app (U K j)).hom.comp (chartEquiv K j).toRingHom
    ∀ (_aff : IsAffineOpen W) (hw : W = n6SectionStalkOpen L (t i)),
      N6BoundsOver q (fun l => n6SectionRatioRes L t i l hw.le) := by
  intro j W q aff hw
  exact n6BoundsFixed (K := K) (H := {k : Option (Fin g) // k ≠ j})
    (B := Γ(Y.left,W)) q (fun l => n6SectionRatioRes L t i l hw.le)
    (n6BoundsScalar Y π base j aff)

#print axioms n6ActualSectionBounds
end
end Q484.Projection
