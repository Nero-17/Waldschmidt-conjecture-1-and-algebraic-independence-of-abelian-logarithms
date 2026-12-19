import Q484.SingleCrystal.ChainSelectJin
import Q484.HeightFull.ActionArchInput
namespace Q484.JointCrystal
open Q484.HeightFull Q484.JointCrystal WeierstrassCurve.Affine
open CategoryTheory AlgebraicGeometry Q484.Geometry Q484.Local Q484.AddSection Q484.AddChange
open Q484.Projection.ProjectiveChart Q484.HeightGrid Q484.Height
open Q484.Curve Q484.Main
open scoped CategoryTheory.MonObj Classical
set_option synthInstance.maxHeartbeats 250000
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
set_option quotPrecheck false
variable {K : Type} [Field K] [NumberField K] (g₂ g₃ : K)
variable [((markedShort g₂ g₃)).IsElliptic]
attribute [local instance] ActionJinModel.group ActionJinModel.comm
theorem chainSelectClassical [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
    (fm : ActionJinClassification jin)
    (law : ActionArchLaw g₂ g₃ jin) (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    ∃ M : ManyNodeVectorModel K,
        (∃ i : jin.X ≅ M.A.variety, IsMonHom i.hom ∧ IsMonHom i.inv ∧ i.hom.left ≫ M.e = jin.i) ∧ Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆) ∧
        M.E.universal ∧ M.E.degree = 1 ∧
        Nonempty (∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂) ∧
      ∃ data : MarkedArchClassical M.E M.e M.s M.c g₂,
        Function.Injective data.Λ ∧ 0 < (data.periods.a / data.periods.b).im ∧ data.X = FW.wp data.periods ∧
        (∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z) ∧
      ∃ uK : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
        (∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
          tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = uK y ∧
          ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
            ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j) ∧
      ∃ u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point,
        ∃ b : M.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D),
        (letI := weierstrassAction (markedShort g₂ g₃) D
         ∀ (g : D ≃ₐ[K] D) z, b (g • z) = g • b z) ∧
        (∀ z x y h, b z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2,
            pivotRatios M.e 2 z hy = ![x,y,1]) ∧
        ∃ d : CurveBetti (markedShort g₂ g₃) D,
        d.Λ = data.Λ ∧
        (∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h) ∧
        (∀ z, data.S z = 0 ↔ d.exp z = 0) ∧
        (∀ z, d.exp z = u (data.projC z)) ∧
        u = uK.trans ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).trans
          (markedTransport (markedComplexCurve (F:=D) g₂ g₃)).symm) ∧
        (∀ a, u (restrictPoints M.A.variety (fieldTowerArrow K D ℂ) a) =
            complexPointEmbedding (markedShort g₂ g₃) D (b a)) := by
  exact chainSelectJin g₂ g₃ D jin fm (actionArchInput g₂ g₃ jin law lattice uniform sigma)
#print axioms chainSelectClassical
end Q484.JointCrystal
