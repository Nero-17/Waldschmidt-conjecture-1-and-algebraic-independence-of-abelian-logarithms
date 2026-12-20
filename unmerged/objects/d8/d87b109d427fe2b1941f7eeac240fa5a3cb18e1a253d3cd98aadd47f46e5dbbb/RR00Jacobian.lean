import Q484.Curve.RR00Low
import Q484.Curve.RR00Pic
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra schemePointZariski pointZariski sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem rr00Jacobian [CharZero F] [IsAlgClosed F]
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
    (C₀ : Over (Spec (.of ℚ))) (o₀ : fieldSource ℚ ⟶ C₀)
    (ident : ambientBase C₀ F ≅ C)
    (aj :
      letI : ∀ x : (fieldSource F ⟶ C), IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
      let o := ambientBasePoint (fieldPointArrow ℚ F ≫ o₀) ≫ ident.hom
      ∃ (π : ∀ x : (fieldSource F ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x))
        (eJ : ((stollDegree (X := (fieldSource F ⟶ C))).ker ⧸ rr00Pic C hd.le π irr) ≃+
          (modelBaseObject B₀ F).points),
      ∀ (x : fieldSource F ⟶ C) (d : (stollDegree (X := (fieldSource F ⟶ C))).ker),
        d.val = Finsupp.single x 1 - Finsupp.single o 1 →
        eJ (QuotientAddGroup.mk d) =
          (Additive.ofMul (x ≫ f) : (modelBaseObject B₀ F).points))
    (rr :
    letI := stollFieldAlgebra C
    letI : ∀ x : (fieldSource F ⟶ C), IsDiscreteValuationRing (stollStalk C x) := stollSmoothDVR C hd
    letI : ∀ x : (fieldSource F ⟶ C), IsScalarTower F (stollStalk C x) C.left.functionField := stollFieldTower C
    ∀ (π : ∀ x : (fieldSource F ⟶ C), stollStalk C x) (irr : ∀ x, Irreducible (π x)) (δ : Derivation F C.left.functionField C.left.functionField), δ ≠ 0 →
      ∀ (a : (fieldSource F ⟶ C) → C.left.functionFieldˣ) (R : (fieldSource F ⟶ C) →₀ ℤ),
      (∀ x, (a x).val = (δ (algebraMap (stollStalk C x) C.left.functionField (π x)))⁻¹) →
      (∀ x, stollPrincipal C hd.le π irr (a x) x = R x) →
      ∀ d : (fieldSource F ⟶ C) →₀ ℤ, (∀ x, 0 ≤ d x) → (finrank F (stollSections C π irr d) : ℤ) - finrank F (stollSections C π irr (R-d)) =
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
  let o : fieldSource F ⟶ C := ambientBasePoint (fieldPointArrow ℚ F ≫ o₀) ≫ ident.hom
  obtain ⟨π, irr, eJ, based⟩ := aj
  refine rr00Low e B₀ Bfac basis p embedding orth complement main positive simple
    P ρ h φ low hg C f hd C₀ o₀ ident (stollDegree (X := (fieldSource F ⟶ C))).ker
    (fun _ => Iff.rfl) (rr00Pic C hd.le π irr) eJ ?_ rr
  have hz : (Additive.ofMul (o ≫ f) : (modelBaseObject B₀ F).points) = 0 := by
    have h := based o 0 (by exact (sub_self _).symm)
    rw [← h]
    change eJ ((QuotientAddGroup.mk' (rr00Pic C hd.le π irr)) 0) = 0
    rw [map_zero, map_zero]
  intro x d hd'
  exact (based x d hd').trans (by rw [show
    (Additive.ofMul ((ambientBasePoint (fieldPointArrow ℚ F ≫ o₀) ≫ ident.hom) ≫ f) :
      (modelBaseObject B₀ F).points) = 0 from hz, sub_zero])

#print axioms rr00Jacobian
end Q484.Curve
