import Q484.SingleCrystal.ChainSigmaSectionRepZero
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.Main Q484.Curve WeierstrassCurve.Projective Q484.Height Q484.JointCrystal
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
private theorem repCastSome {D H : WeierstrassCurve.Affine ℂ} (eq : D = H)
    (x y : ℂ) (h : D.Nonsingular x y) :
    ∃ k, markedTransport eq (.some x y h) = .some x y k := by
  subst H
  exact ⟨h,rfl⟩

theorem chainSigmaSectionRepCast {F : Type} [Field F] [CharZero F] [DecidableEq F] [Algebra F ℂ] {K : Type} [Field K] [NumberField K] [Algebra K ℂ]
    [Algebra K F] [IsScalarTower K F ℂ]
    (M : ManyNodeVectorModel K) (g₂ : K) (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (zero : ∃ hv : (0 : M.A.pointsOver ℂ).toMul.left (⊥ : PrimeSpectrum ℂ) ∈ M.e ⁻¹ᵁ U K 1,
      pivotRatios M.e 1 (0 : M.A.pointsOver ℂ) hv = ![0,1,0])
    (ρ : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange F).baseChange ℂ).Point)
    {exp : ℂ →+ (((markedShort g₂ g₃).baseChange F).baseChange ℂ).Point}
    (law : ∀ z, ρ (data.projC z) = exp z)
    (aff : ∀ z, data.S z ≠ 0 → ∃ h, exp z = .some (data.X z) (data.Y z/2) h) :
    ∃ u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point,
    ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j := by
  let e := (markedComplexCurve (F:=F) g₂ g₃).trans (markedComplexCurve (F:=K) g₂ g₃).symm
  refine ⟨ρ.trans (markedTransport e),chainSigmaSectionRepZero M g₂ data g₃ zero _
    (exp := (markedTransport e).toAddMonoidHom.comp exp) (fun z => congrArg (markedTransport e) (law z)) ?_⟩
  intro z hz
  obtain ⟨h,he⟩ := aff z hz
  change ∃ k, markedTransport e (exp z) = .some (data.X z) (data.Y z/2) k
  rw [he]
  exact repCastSome e _ _ h
#print axioms chainSigmaSectionRepCast
end Q484.HeightFull
