import Q484.Curve.SectionTwelveCommonZeroN7
namespace Q484.Curve
open scoped Matrix TensorProduct CategoryTheory.MonObj CategoryTheory.Obj
open Q484.Spread Q484.Local CategoryTheory.Limits Q484.Rank Module Filter Topology AlgebraicGeometry CategoryTheory Q484.Geometry
variable {F : Type} [Field F]

attribute [local instance] Lie.localAlgebra sectionAlgebra
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 200000
set_option maxHeartbeats 9000000 in
theorem sectionTwelveCommonMembershipN7 [CharZero F] [IsAlgClosed F]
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
    (C : Over (Spec (.of F))) (f : C ⟶ (modelBaseObject B₀ F).variety) [IsClosedImmersion f.left]
    [IsIntegral C.left] [IsProper C.hom] [Smooth C.hom] (hd : topologicalKrullDim C.left = 1)
    (x : fieldSource F ⟶ C) :
    letI := embedding.toAlgebra
    let A := modelBaseObject B₀ F
    let Γ := (modelInclusion A B₀ (modelBaseIso B₀ F)).range
    let H := cpBasisLog A basis p
    let N := A.basisLog basis p (PadicComplex p)
    x ∈ commonZeros Γ (stollCurvePoints C A f) N (PadicComplex p) →
      ∃ (B : C.left.Opens) (_ : IsAffineOpen B) (hx : pointSupport C x ∈ B)
        (y : PadicComplex p → (Over.mk (fieldSpecMap F (PadicComplex p)) ⟶ C))
        (hy : ∀ w, (y w).left (⊥ : PrimeSpectrum (PadicComplex p)) ∈ B),
        y 0 = fieldPointArrow F (PadicComplex p) ≫ x ∧
        (∀ a, AnalyticAt (PadicComplex p) (fun w => sectionValue B a (y w).left (hy w)) 0) ∧
        ∃ b : Γ(C.left,B), ((fun w => sectionValue B b (y w).left (hy w)) =ᶠ[𝓝 0] fun w => w) ∧
        Irreducible (C.left.presheaf.germ B (pointSupport C x) hx b) ∧
        let v : PadicComplex p → A.trivialExtension.ambientPoints (PadicComplex p) :=
          fun w => Additive.ofMul (y w ≫ f)
        let g := fun w => H (v w)
        AnalyticAt (PadicComplex p) g 0 ∧
        annihilatorIdeal (Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)))
          (localIntegralTaylor g) = RingHom.ker (PowerSeries.constantCoeff (R := PadicComplex p)) := by
  classical
  letI := embedding.toAlgebra
  intro A Γ H N hx0
  have hx : H (Additive.ofMul ((fieldPointArrow F (PadicComplex p) ≫ x) ≫ f)) ∈
      Submodule.span (PadicComplex p) (N '' (Γ : Set A.points)) := by
    rw [Category.assoc]
    change cpBasisLog A basis p (A.extend (PadicComplex p) (stollCurvePoints C A f x)) ∈ _
    rw [(cpBasisLog_spec A basis p).2.1]
    rw [commonZeros_eq] at hx0
    exact hx0
  exact sectionTwelveCommonZeroN7 e B₀ Bfac basis p embedding orth complement main positive simple P ρ h φ low C f hd x hx

#print axioms sectionTwelveCommonMembershipN7
end Q484.Curve
