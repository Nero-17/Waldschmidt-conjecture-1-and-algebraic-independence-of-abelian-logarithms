import JActualMilneCpShared
import JActualMilneInteriorBudget
import JActualMilneInnerApprox
namespace Q484.Main
open Q484.Rank Q484.Geometry Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.Projection Q484.Projection.ProjectiveChart Q484.Division Q484.Local
open CategoryTheory AlgebraicGeometry Q484.Spread Filter Topology
open scoped CategoryTheory.MonObj TensorProduct Classical
open Q484.Readout Q484.TangentBase MvPolynomial Q484.Refs25 CategoryTheory.Limits
open Q484.AddChange Q484.PositiveSection Q484.Mixed Q484.Arch
attribute [local instance] sectionAlgebra VectorExtension.ambientTopology
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

open Module
theorem actualMilneCpInterior (r : Q484.Refs25.Sources) (distance : corpetModel)
    (inner : ∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.milneInnerApproximation E u i q)
    (fanWan : FanWan52)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : milneBoundaryInterior) (T : ImageTarget) (ordinary : T.ordinary)
    (f : ℝ × ℝ → T.Y) (iso : ∀ a b, T.dist (f a) (f b) = cartesianLength a b)
    (K : Type) [Field K] [CharZero K] [IsAlgClosed K] [Algebra.IsAlgebraic ℚ K]
    (p : ℕ) [Fact p.Prime] (emb : K →+* PadicComplex p)
    (B : AbelianVariety K) (E : VectorExtension B) (hu : E.universal)
    (y : B.points) (hy : B.cyclicDense y)
    (mw : ∀ A : AbelianVariety ℚ, Module.Finite ℤ A.points)
    (A : AbelianVariety ℚ) (simple : d11ClosedSimple A)
    (P : AbelianVariety ℚ)
    (π : powerIndex A (AlgebraicClosure ℚ) → (P.variety ⟶ A.variety))
    [∀ i, IsMonHom (π i)]
    (h : IsLimit (Fan.mk (f := fun _ : powerIndex A (AlgebraicClosure ℚ) => A.variety) P.variety π))
    (complement : ∀ (B : AbelianVariety ℚ) (i : B.variety ⟶ P.variety)
      [IsMonHom i], IsClosedImmersion i.left →
      ∃ (C W : AbelianVariety ℚ) (q : W.variety ⟶ B.variety)
        (t : W.variety ⟶ C.variety) (_hq : IsMonHom q) (_ht : IsMonHom t)
        (_h : IsLimit (BinaryFan.mk q t))
        (k : C.variety ⟶ P.variety) (_hk : IsMonHom k),
        let a := (q ≫ i) * (t ≫ k)
        IsMonHom a ∧ IsFinite a.left ∧ Surjective a.left)
    (inverse : ∀ (W : AbelianVariety ℚ) (a : W.variety ⟶ P.variety)
      [IsMonHom a], IsFinite a.left → Surjective a.left →
      Flat a.left ∧ ∃ (u : P.variety ⟶ W.variety) (_hu : IsMonHom u),
        ∀ y : P.variety.left, a ≫ u = W.multiplication (a.left.finrank y)) :
    letI := emb.toAlgebra
    milneSharedTriangle ∧
    (∀ {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
      {A : AbelianVariety K} (E : VectorExtension A) {m : ℕ}
      (u : A.variety.left ⟶ space (Fin m) K) [IsClosedImmersion u]
      (i : Fin m) (q : poly K i →ₐ[K] Γ(A.variety.left,u ⁻¹ᵁ U K i)),
      Q484.ChartFull.characterSection84 E u i q) ∧
    (probeEuclideanTarget (Q484.Perimeter.ambientPlaneCost1454 T f)).ordinary ∧
    d11MilneIsogeny24 P ∧
    (∀ q : ℕ, ∀ [Fact q.Prime], waldschmidtAllSubgroups q A) ∧
    let g := finrank K (lieSpace B.variety B.origin)
    finrank K (lieSpace E.total E.origin) = 2 * g ∧
    (∃ x : E.points, E.project (fieldSource K) x = y) ∧
    ∀ (b : Basis (Fin (2 * g)) K (lieSpace E.total E.origin))
      (c : Basis (Fin g) K (lieSpace B.variety B.origin)),
    ∃ (C : E.parameters (Fin (2 * g))) (D : B.parameters (Fin g))
      (log : E.points →+ (Fin (2 * g) → PadicComplex p)),
      E.goodParameters C ∧ B.goodParameters D ∧
      (∀ v i, Lie.eval E.total E.origin v (C.germ i) = b.repr v i) ∧
      (∀ v i, Lie.eval B.variety B.origin v (D.germ i) = c.repr v i) ∧
      E.normalizedLog p C log ∧ B.normalizedLog p D (B.basisLog c p (PadicComplex p)) ∧
      AlgebraicIndependent K (B.basisLog c p (PadicComplex p) y) ∧
      ∀ x : E.points, E.project (fieldSource K) x = y → AlgebraicIndependent K (log x) := by
  have canonical : milneCanonicalCut := by
    apply milneCanonicalCutIff.mpr
    intro F _ _ _ A' E' m u _ i q
    exact Q484.ChartFull.milneCutoffOfInner E' u i q (inner E' u i q)
  exact actualMilneCpShared r distance canonical fanWan extension comparison
    (milneBoundaryOfInterior boundary) T ordinary f iso K p emb B E hu y hy mw A simple P π h
    complement inverse

end Q484.Main
