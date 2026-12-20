import Q484.SingleCrystal.ChainSigmaCanonical
import Q484.SingleCrystal.ChainSigmaSectionMilne
import Q484.SingleCrystal.ChainVectorModel
import Q484.HeightFull.MarkedArchAffine
namespace Q484.HeightFull
open CategoryTheory AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
open Q484.AddChange Q484.AddSection Q484.Local CategoryTheory.Limits
open Q484.Projection.ProjectiveChart AlgebraicGeometry.AffineSpace
set_option maxHeartbeats 4000000
set_option backward.isDefEq.respectTransparency false
variable {K : Type} [Field K]
    {C : AbelianVariety K} {T : Over (Spec (CommRingCat.of K))} [GrpObj T]
    [IsCommMonObj T]
    [Algebra K ℂ]
local notation "E" => schemePoints C.variety (Over.mk (fieldSpecMap K ℂ))
local notation "G" => schemePoints T (Over.mk (fieldSpecMap K ℂ))
open Q484.Height.IntegralTorus
local notation "H" => schemePoints C.variety (Over.mk (fieldSpecMap K K))
local notation "V" => schemePoints T (Over.mk (fieldSpecMap K K))

open Q484.Height Q484.Height.MarkedUnit Filter Topology
local notation "O" => Over.mk (𝟙 (Spec (CommRingCat.of K)))
local notation "BK" => schemePoints C.variety O
open Q484.AddGraph
attribute [local instance] sectionAlgebra
open Q484.HeightComplex Q484.Main Q484.Curve Q484.HeightGrid WeierstrassCurve.Affine
open Q484.JointCrystal
open Q484.Height.SigmaPeriods Q484.Height.MarkedProjection Q484.Height.MarkedProjectionData
set_option maxRecDepth 12000
theorem chainSigmaSectionOrigin [NumberField K] (M : ManyNodeVectorModel K)
    (g₂ : K)
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j)
    (φK : M.A.points →+ (markedShort g₂ g₃).Point)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv M.A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 (markedSelfEquiv M.A.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) :
    ∃ (D : SigmaExtension (markedShort g₂ g₃).Point K) (log : (markedShort g₂ g₃).Point → ℂ),
      (∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
        sigmaMultiply data.S (log a) (log b) (log c)) ∧
      ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
        markedMapPoint (algebraMap K ℂ) g₂ g₃ a := by
  let f := u.trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃))
  let bm := f.symm.toAddMonoidHom.comp (markedMapPoint (algebraMap K ℂ) g₂ g₃)
  obtain ⟨_,base⟩ := markedSelfArchBase M.e g₂ g₃ u rep φK inj compat
  choose log law using fun a => data.onto (bm a)
  let τ := IsScalarTower.toAlgHom K K ℂ
  let m := markedSelfEquiv M.A.variety
  let φ := φK.comp m.symm.toAddMonoidHom
  have hc : ∀ z x y h, φ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 z hy = ![x,y,1] := by
    intro z x y h heq
    have ht := compat (m.symm z) x y h heq
    change ∃ hy : (m (m.symm z)).toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
      pivotRatios M.e 2 (m (m.symm z)) hy = ![x,y,1] at ht
    rwa [m.apply_symm_apply] at ht
  have xy (a : (markedShort g₂ g₃).Point) (z : ℂ) (hz : data.projC z = bm a) (hn : a ≠ 0) :
      algebraMap K ℂ (markedX a) = data.X z ∧ algebraMap K ℂ (markedY a) = data.Y z := by
    obtain ⟨b,rfl⟩ := sur a
    have eq : data.projC z = restrictPoints M.A.variety (changeArrow τ) (m b) := by
      refine hz.trans ((base b).trans ?_)
      apply Additive.toMul.injective
      apply Over.OverMorphism.ext
      change fieldSpecMap K ℂ ≫ b.toMul.left = fieldSpecMap K ℂ ≫ fieldSpecMap K K ≫ b.toMul.left
      rw [markedSelfMap,Category.id_comp]
    have ne : m b ≠ 0 := (map_ne_zero_iff m m.injective).mpr (fun h => hn ((congrArg φK h).trans (map_zero φK)))
    have hh := markedArchAffineXY (A:=M.A) M.e g₂ g₃ φ (inj.comp m.symm.injective) hc τ
      data.projC data.X data.Y data.chart (m b) z eq ne
    have eqb : φK b = φ (m b) := congrArg φK (m.symm_apply_apply b).symm
    exact ⟨(congrArg (fun a : (markedShort g₂ g₃).Point => algebraMap K ℂ (markedX a)) eqb).trans hh.1,
      (congrArg (fun a : (markedShort g₂ g₃).Point => algebraMap K ℂ (markedY a)) eqb).trans hh.2⟩
  obtain ⟨D,realize⟩ := chainSigmaCanonical data.h data.disc bm data.projC data.exactness
    data.hz log law g₂ markedX markedY (fun a z h hn => (xy a z h hn).1)
    (fun a z h hn => (xy a z h hn).2) data.ode
  exact ⟨D,log,realize,fun a => f.eq_symm_apply.mp (law a)⟩
#print axioms chainSigmaSectionOrigin
end Q484.HeightFull
