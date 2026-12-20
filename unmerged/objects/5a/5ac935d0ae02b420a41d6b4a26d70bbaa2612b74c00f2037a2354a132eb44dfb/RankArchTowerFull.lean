import Q484.HeightFull.ActionOrbitSelectedFull
import Q484.HeightFull.ActionMilneFamily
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
theorem rankArchTowerFull [NumberField K] {I : Type} {J : I → Type}
    (Vec : VectorExtension C)
    (e : C.variety.left ⟶ space (Fin 3) K) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) K = C.variety.hom)
    (s : ∀ i, standardObject C e i ⟶ Vec.total) (c g₂ : K)
    (data : MarkedArchClassical Vec e s c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : C.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : C.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, J i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : ∀ i, J i → Over (Spec (.of K))) [∀ i j, GrpObj (T' i j)] [∀ i j, IsCommMonObj (T' i j)]
    (π : ∀ i j, T' i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ i j, φK (P i j) ≠ 0)


    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw K)
    (models : ∀ i j, ActionMilneModel (π i j) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j))) :
    ∀ {F : Type} [Field F] [CharZero F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ],
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=F) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K F) (P i j)
    ∀ (DF : SigmaExtension ((markedShort g₂ g₃).baseChange F).Point F)
      (φ : C.pointsOver F →+ Point ((markedShort g₂ g₃).baseChange F)) (_ : Function.Injective φ)
      (_ : ∀ z x y h, φ z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U K 2, pivotRatios e 2 z hy = ![x,y,1])
      (logF : Point ((markedShort g₂ g₃).baseChange F) → ℂ)
      (_ : ∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) F a)
      (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c)),
    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ (models i j).inc) ∧
      (∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))) ∧
      ∀ i j b, b ≠ 0 → b ≠ -mark i j →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          u ≫ vectorOpenMap C (models i j).Uₐ = b.toMul ∧ u ≫ actionMilneSection (models i j) = (sF i j b).toMul := by
  obtain ⟨rigid,hmon,comult,_,heq⟩ := actionMilneFamily (C:=C) e g₂ g₃ u rep φK inj compat
    data.projC log lift P T' π torusLaw models
  letI := hmon
  obtain ⟨_,Uₐ,sT,_,_,_,_,chosen,_,_,tower⟩ := actionOrbitSelectedFull (C:=C)
    Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA T' π log realize lift hq
    rigid comult models heq
  intro F _ _ _ _ _ moveL proj move uni mark DF φ injF compatF logF lawF realizeF p
  obtain ⟨κ,sF,hsF,hi,hμ,chart⟩ := tower DF φ injF compatF logF lawF realizeF
  refine ⟨κ,sF,hsF,?_,hμ,?_⟩
  · intro i j a
    rw [← heq]
    exact hi i j a
  · intro i j b nz neg
    obtain ⟨v,hv,ev⟩ := chart i j b nz neg
    have align (O' : C.variety.left.Opens) (s' : vectorOpen C O' ⟶ T' i j)
        (ee : O' = (models i j).Uₐ) (es : HEq s' (actionMilneSection (models i j)))
        (w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C O')
        (hw : w ≫ vectorOpenMap C O' = b.toMul) (ew : w ≫ s' = (sF i j b).toMul) :
        ∃ w : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (models i j).Uₐ,
          w ≫ vectorOpenMap C (models i j).Uₐ = b.toMul ∧
            w ≫ actionMilneSection (models i j) = (sF i j b).toMul := by
      subst O'
      exact ⟨w,hw,(congrArg (fun f => w ≫ f) (eq_of_heq es)).symm.trans ew⟩
    exact align _ _ (chosen i j).1 (chosen i j).2 v hv ev
#print axioms rankArchTowerFull
end Q484.HeightFull
