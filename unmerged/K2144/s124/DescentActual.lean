import Q484.Curve25.BlockIntroductionHigh
import Q484.Curve25.MilneComplement
import Q484.Curve.AJLow23

namespace Q484.Curve
open Q484.Main Q484.Spectral Q484.Tensor Q484.OneEquation
open Q484.HeightFull
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra schemePointZariski pointZariski sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 14000000 in
theorem descentActual25 [CharZero F] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (milne : milneAddition25 F)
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
    [Module.Finite ℤ B₀.points] (hg : 0 < g)
    (C : Over (Spec (.of F))) [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom]
    (f : C ⟶ (modelBaseObject B₀ F).variety) (hd : topologicalKrullDim C.left = 1)
    (o : fieldSource F ⟶ C)
    (rep : ∀ z : (modelBaseObject B₀ F).points, ∃ d : (fieldSource F ⟶ C) →₀ ℤ,
      d.sum (fun _ n => n) = 0 ∧
      d.sum (fun x n => n • (Additive.ofMul (x ≫ f) : (modelBaseObject B₀ F).points)) = z)
    (rr :
    letI := stollFieldAlgebra C
    letI : ∀ x : (fieldSource F ⟶ C), IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : (fieldSource F ⟶ C), IsScalarTower F (stollStalk C x) C.left.functionField := stollFieldTower C
    ∀ (π : ∀ x : (fieldSource F ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x)) (δ : Derivation F C.left.functionField C.left.functionField), δ ≠ 0 →
      ∀ (a : (fieldSource F ⟶ C) → C.left.functionFieldˣ) (R : (fieldSource F ⟶ C) →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) →
      finrank F (stollSections C π irr 0) = 1 ∧ ∀ d, (finrank F (stollSections C π irr d) : ℤ) - finrank F (stollSections C π irr (R-d)) =
        stollDegree d + 1 - (g : ℤ)),
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let Γ := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    letI := stollFieldAlgebra C
    letI : ∀ x : (fieldSource F ⟶ C), IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : (fieldSource F ⟶ C), IsScalarTower F (stollStalk C x) C.left.functionField := stollFieldTower C
    let L := A.basisLog basis p (PadicComplex p)
      ∀ (q : ℕ) [Fact q.Prime] [Algebra F (PadicComplex q)],
      let H := cpBasisLog A basis q
      let N := A.basisLog basis q (PadicComplex q)
      commonZeros Γ (stollCurvePoints C A f) L (PadicComplex p) =
        commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q) ∧
      ∀ x ∈ commonZeros Γ (stollCurvePoints C A f) N (PadicComplex q),
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex q → (Over.mk (fieldSpecMap F (PadicComplex q)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex q)) ∈ B),
        y 0 = fieldPointArrow F (PadicComplex q) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex q) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex q → A.trivialExtension.ambientPoints (PadicComplex q) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w - v 0)
        AnalyticAt (PadicComplex q) g 0 ∧
        ExactSeriesOrder (annihilatorIdeal (Submodule.span (PadicComplex q) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g)) 1) := by
  constructor
  · exact blockIntroductionHigh25 e B₀ Bfac basis p embedding orth (milneComplement25 milne) refs extension comparison boundary plane positive simple P ρ h φ
  · exact ajLow23 e B₀ Bfac basis p embedding orth (milneComplement25 milne) (introduction25 refs extension comparison boundary plane).2.1 positive simple P ρ h φ

#print axioms descentActual25
end Q484.Curve
