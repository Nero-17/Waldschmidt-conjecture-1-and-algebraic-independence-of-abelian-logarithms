import Q484.SingleCrystal.ChainSelectClassical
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
variable [Algebra K ℂ] [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).IsElliptic]
    (D : Type) [Field D] [CharZero D] [Algebra K D] [Algebra D ℂ]
    [IsScalarTower K D ℂ] [IsAlgClosed D] [DecidableEq D]
    (jin : ActionJinModel (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)

structure Entry75JinSelection where
  M : ManyNodeVectorModel K
  iso : ∃ i : jin.X ≅ M.A.variety, IsMonHom i.hom ∧ IsMonHom i.inv ∧ i.hom.left ≫ M.e = jin.i
  range_eq : Set.range M.e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆)
  universal : M.E.universal
  degree : M.E.degree = 1
  family : ∀ σ : K →ₐ[ℚ] ℂ, letI := σ.toRingHom.toAlgebra; MarkedArchClassical M.E M.e M.s M.c g₂
  data : MarkedArchClassical M.E M.e M.s M.c g₂
  inj : Function.Injective data.Λ
  orient : 0 < (data.periods.a / data.periods.b).im
  wp : data.X = FW.wp data.periods
  deriv : ∀ z, data.S z ≠ 0 → HasDerivAt data.ζ (-data.X z) z
  uK : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point
  rep : ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
          tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = uK y ∧
          ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
            ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j
  u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange D).baseChange ℂ).Point
  b : M.A.pointsOver D ≃+ Point ((markedShort g₂ g₃).baseChange D)
  hb : letI := weierstrassAction (markedShort g₂ g₃) D
       ∀ (g : D ≃ₐ[K] D) z, b (g • z) = g • b z
  compat : ∀ z x y h, b z = .some x y h →
          ∃ hy : z.toMul.left (⊥ : PrimeSpectrum D) ∈ M.e ⁻¹ᵁ U K 2,
            pivotRatios M.e 2 z hy = ![x,y,1]
  d : CurveBetti (markedShort g₂ g₃) D
  period : d.Λ = data.Λ
  aff : ∀ z, data.S z ≠ 0 → ∃ h, d.exp z = .some (data.X z) (data.Y z/2) h
  zero : ∀ z, data.S z = 0 ↔ d.exp z = 0
  law : ∀ z, d.exp z = u (data.projC z)
  cast : ∀ a, u (restrictPoints M.A.variety (fieldTowerArrow K D ℂ) a) =
            complexPointEmbedding (markedShort g₂ g₃) D (b a)

theorem entry75JinSelect
    (fm : ActionJinClassification jin)
    (law : ActionArchLaw g₂ g₃ jin) (lattice : entry75LatticeExistence)
    (uniform : entry75ShortUniformization) (sigma : ActionArchSigma) :
    Nonempty (Entry75JinSelection g₂ g₃ D jin) := by
  obtain ⟨M,i,r,h,k,⟨f⟩,data,inj,orient,wp,deriv,uK,rep,u,b,hb,compat,d,period,aff,zero,l,_,cast⟩ :=
    chainSelectClassical g₂ g₃ D jin fm law lattice uniform sigma
  exact ⟨⟨M,i,r,h,k,f,data,inj,orient,wp,deriv,uK,rep,u,b,hb,compat,d,period,aff,zero,l,cast⟩⟩
#print axioms entry75JinSelect
end Q484.JointCrystal
