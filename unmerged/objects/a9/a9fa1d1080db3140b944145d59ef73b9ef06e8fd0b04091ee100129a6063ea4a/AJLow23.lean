import Q484.Curve.SectionTwelveDivisorDenseN7
import Q484.Curve.StollBasisSimple
import Q484.Curve.StollLowRank
import Q484.Curve.StollModelRank
import Q484.Curve.SectionTwelveHighMilne
import Q484.Curve.StollFirstOrder
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra schemePointZariski pointZariski sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem ajLow23 [CharZero F] [IsAlgClosed F]
    {I : Type} [Fintype I] (e : I → ℕ) [Countable F] [Algebra.IsAlgebraic ℚ F]
    (B₀ : AbelianVariety ℚ) (Bfac : I → AbelianVariety ℚ) {g : ℕ}
    (basis : Basis (Fin g) F (lieSpace (modelBaseObject B₀ F).variety (modelBaseObject B₀ F).origin))
    (p : ℕ) [Fact p.Prime] (embedding : F →+* PadicComplex p)
    (orth : ∀ i j, i ≠ j → ∀ g : (Bfac i).variety ⟶ (Bfac j).variety, ∀ [IsMonHom g], g = 1)
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (main : allPlacesAbelianLogarithm)
    (positive : ∀ i, 0 < Module.finrank F (lieSpace (modelBaseObject (Bfac i) F).variety (modelBaseObject (Bfac i) F).origin))
    (simple : ∀ i, modelSimple (modelBaseObject (Bfac i) F) (Bfac i) (modelBaseIso (Bfac i) F))
    -- Milne, Abelian Varieties, Theorem 12.5 applied to End over F.
    [∀ i, Module.Finite ℤ ↥(fieldEndRing (modelBaseObject (Bfac i) F) F)]
    [∀ i, Module.Finite ℤ (Bfac i).points]
    (P : AbelianVariety ℚ) (ρ : ∀ j : Σ i, Fin (e i), P.variety ⟶ (Bfac j.1).variety)
    [∀ j, IsMonHom (ρ j)]
    (h : IsLimit (Fan.mk (f := fun j : Σ i, Fin (e i) => (Bfac j.1).variety) P.variety ρ))
    (φ : B₀.variety ⟶ P.variety) [IsMonHom φ] [IsFinite φ.left] [Surjective φ.left] [Etale φ.left]
    (low : ∀ i, finrank ℤ (Bfac i).points <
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
        stollDegree d + 1 - (g : ℤ)) :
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
          (localIntegralTaylor g)) 1 := by
  classical
  letI := embedding.toAlgebra
  letI := stollFieldAlgebra C
  letI : ∀ x : (fieldSource F ⟶ C), IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
  letI : ∀ x : (fieldSource F ⟶ C), IsScalarTower F (stollStalk C x) C.left.functionField := stollFieldTower C
  let A := modelBaseObject B₀ F
  let G := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
  obtain ⟨chart,good,hc,_,_,Jbase,_,_,bot,_⟩ := sectionTwelveHighMilne e B₀ Bfac basis p embedding orth
    complement main positive simple P ρ h φ
  obtain ⟨fin,eq⟩ := stollModelRank B₀ F
  letI : Module.Finite ℚ (TensorProduct ℤ ℚ G) := fin
  have rank : finrank ℚ (TensorProduct ℤ ℚ G) < g := eq.trans_lt
    (stollLowRank e B₀ Bfac P ρ h φ _ Jbase low hg)
  have gen := sectionTwelveDivisorDenseN7
    (fun x : fieldSource F ⟶ C => (Additive.ofMul (x ≫ f) : (modelBaseObject B₀ F).points)) o rep
  refine stoll_basis_simple C main A f hd basis G p rank gen ?_ (bot low) ?_
  · intro π irr δ hδ a R ha hR
    obtain ⟨hc,hdim⟩ := rr π irr δ hδ a R ha hR
    have hz := hdim 0
    rw [sub_zero, hc] at hz
    simp [stollDegree] at hz
    omega
  · intro π irr δ hδ a R ha hR d
    obtain ⟨hc,hdim⟩ := rr π irr δ hδ a R ha hR
    have hz := hdim 0
    rw [sub_zero, hc] at hz
    simp [stollDegree] at hz
    have he : finrank F (stollSections C π irr R) = g := by omega
    rw [he]
    exact hdim d

#print axioms ajLow23

end Q484.Curve


