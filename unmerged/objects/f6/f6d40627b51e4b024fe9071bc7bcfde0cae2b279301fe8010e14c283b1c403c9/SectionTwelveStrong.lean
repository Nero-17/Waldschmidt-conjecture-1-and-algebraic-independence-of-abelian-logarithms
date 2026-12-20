import Q484.Curve.StollHomFinite
import Q484.Curve.SigmaSplitActual
import Q484.Curve.StollRRSections
import Q484.Curve.CpBasisLog
import Q484.Rank.ComplexPadic
import Q484.Curve.StollAmbientAlgebraic
import Q484.Curve.StollLogClosure
namespace Q484.Curve
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry Q484.Rank Module
open scoped CategoryTheory.MonObj
attribute [local instance] Lie.localAlgebra
set_option maxHeartbeats 5500000
set_option synthInstance.maxHeartbeats 300000
set_option backward.isDefEq.respectTransparency false

private noncomputable def sectionTwelveAuxAlgebra (F L : Type) [Field F] [CharZero F]
    [Algebra.IsAlgebraic ℚ F] [Field L] [CharZero L] [IsAlgClosed L] : Algebra F L :=
  (IsAlgClosed.lift : F →ₐ[ℚ] L).toRingHom.toAlgebra

variable {k F : Type} [Field k] [CharZero k] [Field F] [CharZero F] [Algebra k F]
    [IsAlgClosure k F] [IsAlgClosed F] [Algebra.IsAlgebraic k F] [Algebra.IsAlgebraic ℚ F]
    [Algebra F ℂ]
    {n : ℕ}

variable (B : AbelianVariety k) (X : Over (Spec (.of k))) (g : X ⟶ B.variety)
local notation "AV" => modelBaseObject B F
local notation "ee" => modelBaseIso B F
local notation "cc" => ambientBase X F
local notation "ff" => stollCurvePoints (ambientBase X F) (modelBaseObject B F)
    (CategoryTheory.Functor.map (Over.pullback (fieldSpecMap k F)) g)

attribute [local instance] AbelianVariety.ambientTopology
/-- Paper, lines 4306–4315. The same finite reduced subscheme works for every
finite place. Take W to be the local points and j the continuous map induced
by the chosen embedding of the completion. The identity gives the ambient
closure criterion. The geometric inputs are GGK Thm. 1.1, Riemann–Roch,
Poincaré reducibility, complex uniformization and projectivity. -/
theorem sectionTwelveStrong (main : allPlacesAbelianLogarithm)
    (U : B.variety.left.Opens)
    (h : pointSupport (AV).variety (AV).origin ∈ (pullback.fst B.variety.hom (fieldSpecMap k F)) ⁻¹ᵁ U)
    (s : Fin n → Γ(B.variety.left,U))
    (good : (AV).goodParameters (stollBaseChart B U h s))
    {c : ℕ → ℕ → ℝ} (ggk : GGKUniform stollVeryAmple c)
    [IsProper (cc).hom] [IsIntegral (cc).left]
    (hxC : topologicalKrullDim (cc).left ≤ 1)
    (gen : ∀ (Z : Over (Spec (.of F))) [GrpObj Z] [IsCommMonObj Z]
      (i : Z ⟶ (AV).variety) [IsMonHom i] [IsClosedImmersion i.left],
      (∀ x y, ∃ z : fieldSource F ⟶ Z, z ≫ i = (ff x - ff y).toMul) → Surjective i.left)
    [Algebra F (cc).left.functionField]
    [∀ x : fieldSource F ⟶ cc, IsDiscreteValuationRing (stollStalk cc x)]

    [∀ x : fieldSource F ⟶ cc, IsScalarTower F (stollStalk cc x) (cc).left.functionField]
    (uniformizer : ∀ x : fieldSource F ⟶ cc, stollStalk cc x) (irr : ∀ x, Irreducible (uniformizer x))
    (rr : ∃ genus : ℤ, ∀ D, stollDegree D + 1 - genus ≤ (finrank F (stollSections cc uniformizer irr D) : ℤ))
    (complement : ∀ (P X : AbelianVariety F) (i : X.variety ⟶ P.variety) [IsMonHom i],
      IsClosedImmersion i.left → ∃ (Z : AbelianVariety F) (j : X.variety ⟶ Z.variety)
        (r : Z.variety ⟶ X.variety) (q : Z.variety ⟶ P.variety),
          IsMonHom r ∧ IsMonHom q ∧ j ≫ r = 𝟙 _ ∧ j ≫ q = i ∧ Etale q.left)
    (period : ∀ P : AbelianVariety F, ∃ (d : ℕ) (b : Basis (Fin d) F
      (lieSpace P.variety P.origin)), Nonempty (SigmaExponential P b))
    [FiniteDimensional ℚ (TensorProduct ℤ ℚ B.points)]
    (rank : finrank ℚ (TensorProduct ℤ ℚ B.points) + 2 ≤ n)
    (projective : ∀ Y : AbelianVariety F, ∃ (J : Type) (_ : Fintype J) (v : Y.points → J → F),
      stollProjectiveEmbedding Y v) :
    ∃ (Z : Over (Spec (.of k))) (i : Z ⟶ B.variety),
      IsClosedImmersion i.left ∧ AlgebraicGeometry.IsReduced Z.left ∧
      AlgebraicGeometry.IsFinite Z.hom ∧
      ∀ (q : ℕ) [Fact q.Prime] (embedding : F →+* PadicComplex q),
        letI := embedding.toAlgebra
        ∀ (W : Type) [TopologicalSpace W] (j : W → (AV).pointsOver (PadicComplex q)),
          Continuous j → ∀ (S : Set W),
          j '' S ⊆ restrictPoints (AV).variety (fieldPointArrow F (PadicComplex q)) ''
            ((modelInclusion AV B ee).range : Set (AV).points) →
          ∀ a ∈ Set.range ff,
          restrictPoints (AV).variety (fieldPointArrow F (PadicComplex q)) a ∈ j '' closure S →
          ∃ y : Over.mk (fieldSpecMap k F) ⟶ Z, y ≫ i = (modelPointEquiv AV B ee a).toMul := by
  classical
  letI := sectionTwelveAuxAlgebra F (PadicComplex 2)
  have polar := sigmaComplementPolar complement
  obtain ⟨emptySection,existsSection⟩ := stollRRSections cc hxC uniformizer irr rr
  obtain ⟨Z,i,cl,red,fin,all⟩ := stoll_ambient_algebraic B X g main U h s good 2
    (complexPadic_dense 2) ggk hxC gen uniformizer irr emptySection existsSection
    (fun H i _ hi => polar AV H i hi) rank projective (stollHomFinite (PadicComplex 2) 2 period)
    (sigma_split_actual (PadicComplex 2) 2 sigmaMilneFiniteFlat polar)
  refine ⟨Z,i,cl,red,fin,?_⟩
  intro q _ embedding
  letI := embedding.toAlgebra
  intro W _ j hj S hS a ha hc
  apply all q (PadicComplex q) (complexPadic_dense q) a ha
  exact closure_mono hS (image_closure_subset_closure_image hj hc)

end Q484.Curve
