import Q484.Curve25.BlockIntroductionHigh
import Q484.Curve25.BlockIntroductionLow
open Q484.HeightFull

namespace Q484.Curve
open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem descentJoin25 [CharZero F] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (refs : ClassicalReferences)
    (extension : atg33Placement25) (comparison : atg34Comparison25)
    (boundary : ATG58Boundary71Plane25) (plane : atgComplexFlat25)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    -- Milne, Abelian Varieties, Theorem 12.5 applied to End over F.
    [∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F)]
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    :
    (
    letI := embedding.toAlgebra
    let A₀ := modelBaseObject B₀ F
    let iso₀ := modelBaseIso B₀ F
    let d := fun i => finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin)
    let π := fun i (b : Fin (e i)) => (Over.pullback (fieldSpecMap ℚ F)).map (φ ≫ ρ ⟨i,b⟩)
    letI : ∀ i b, IsMonHom (π i b) := fun i b => by unfold π; infer_instance
    let log₀ := A₀.basisLog basis p (PadicComplex p)
    ∃ (C₀ : A₀.parameters (Fin g)) (good₀ : A₀.goodParameters C₀),
      (∀ v i, Lie.eval A₀.variety A₀.origin v (C₀.germ i) = basis.repr v i) ∧
    ∃ Cfac : ∀ i, (modelBaseObject (Bfac i) F).parameters (Fin (d i)),
      (∀ i, (modelBaseObject (Bfac i) F).goodParameters (Cfac i)) ∧
    ∃ Jbase : (Fin g → F) ≃ₗ[F] (∀ i, Fin (e i) → Fin (d i) → F),
      (∀ k i b l, Jbase (Pi.single k 1) i b l =
        (A₀.trivialExtension.coordinateMatrix C₀
          (A₀.trivial_goodParameters C₀ good₀) ((Cfac i).pull (π i b)
            (MonObj.one_comp (X := fieldSource F) (π i b)))) l k) ∧
      let V := stollFixed A₀ (modelInclusion A₀ B₀ iso₀).range log₀
      (∀ v, v ∈ V ↔ ∀ i, finrank ℤ (Bfac i).points < d i → Jbase v i = 0) ∧
      ((∀ i, finrank ℤ (Bfac i).points < d i) → V = ⊥) ∧
      ∃ (H : AbelianVariety F) (j : H.variety ⟶ A₀.variety) (_ : IsMonHom j),
        IsClosedImmersion j.left ∧ subgroupLie H A₀ j C₀ = V ∧
        (∀ (X : AbelianVariety F) (u : X.variety ⟶ A₀.variety) [IsMonHom u],
          subgroupLie X A₀ u C₀ ≤ V → subgroupPoints X A₀ u ≤ subgroupPoints H A₀ j) ∧
        (∀ y : (modelBaseObject P F).points,
          (∀ i b, finrank ℤ (Bfac i).points < d i →
            mapPoints (modelBaseObject P F) (modelBaseObject (Bfac i) F) ((Over.pullback (fieldSpecMap ℚ F)).map (ρ ⟨i,b⟩)) y = 0) ↔
          ∃ x ∈ subgroupPoints H A₀ j, mapPoints A₀ (modelBaseObject P F) ((Over.pullback (fieldSpecMap ℚ F)).map φ) x = y) ∧
        ∃ (Z : Over (Spec (.of ℚ))) (i : Z ⟶ B₀.variety) (q : P.variety ⟶ Z),
          IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
          IsProper Z.hom ∧ Surjective q.left ∧ IsMonHom (q ≫ i) ∧
          (∃ (_ : GrpObj Z) (_ : IsCommMonObj Z), IsMonHom i) ∧
          ∃ iso : (Over.pullback (fieldSpecMap ℚ F)).obj Z ≅ H.variety,
            iso.hom ≫ j = (Over.pullback (fieldSpecMap ℚ F)).map i ∧
            ∃ (U : Over (Spec (.of ℚ))) (t : U ⟶ P.variety),
              IsClosedImmersion t.left ∧
              Nonempty (IsLimit (Fan.mk (f := fun j : {j : Σ i, Fin (e i) //
                ¬ finrank ℤ (Bfac j.1).points < d j.1} =>
                (Bfac j.val.1).variety) U (fun j => t ≫ ρ j.val))) ∧
              ∃ f : Z ⟶ U, f ≫ t = i ≫ φ ∧ IsFinite f.left ∧ Surjective f.left) ∧
    (∀ (low : ∀ i, finrank ℤ (Bfac i).points <
      finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (C : Over (Spec (.of F))) (f : C ⟶ (modelBaseObject B₀ F).variety) [IsClosedImmersion f.left]
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (x : fieldSource F ⟶ C),
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let Γ := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    let H := cpBasisLog A basis p
    let N := A.basisLog basis p (PadicComplex p)
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex p → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ B),
        y 0 = fieldPointArrow F (PadicComplex p) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex p) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex p) g 0 ∧
        annihilatorIdeal (Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g) = RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex p))) := by
  constructor
  · exact blockIntroductionHigh25 e B₀ Bfac basis p embedding orth complement refs extension comparison boundary plane positive simple P ρ h φ
  · intro low C f hf hC hp hs hd x
    exact blockIntroductionLow25 e B₀ Bfac basis p embedding orth complement refs extension comparison boundary plane positive simple P ρ h φ low C f hd x

#print axioms descentJoin25
end Q484.Curve
