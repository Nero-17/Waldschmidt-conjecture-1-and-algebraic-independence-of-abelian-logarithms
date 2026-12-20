import Q484.HeightFull.ActionCommonKernel
import Q484.HeightFull.ActionSelectedLineFull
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
theorem actionSelectedRigidFull [NumberField K]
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (π : T ⟶ C.variety) [IsMonHom π]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : (φK P) ≠ 0)

    (rigid : schemeTorus K Unit ≅ pullback π (1 : Over.mk (𝟙 _) ⟶ C.variety))
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T from actionKernelIncl π rigid)]
    (comult : actionKernelComult K)
    (model : ActionMilneModel π e (restrictPoints C.variety (fieldPointArrow K ℂ) P))
    (heq : actionKernelIncl π rigid = model.inc) :
    let inc := actionKernelIncl π rigid
    ∃ κK : (markedGroundMap π).ker ≃+ Additive Kˣ,
    (∀ a, (κK.symm a).val.toMul = unitSections K Unit (fun _ => a) ≫ inc) ∧
    ∃ (Uₐ : C.variety.left.Opens) (sT : vectorOpen C Uₐ ⟶ T),
    sT ≫ π = vectorOpenMap C Uₐ ∧
    (Uₐ = model.Uₐ ∧ HEq sT (actionMilneSection model)) ∧
    (∃ (t : BK → schemePoints T O) (ht : ∀ a, markedGroundMap π (t a) = a),
      (∀ b, b ≠ 0 → b ≠ P → b ≠ -P → ∃ u : O ⟶ vectorOpen C Uₐ,
        u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (t b).toMul) ∧
      ∀ a b, κK ⟨t a + t b - t (a+b), by
        change markedGroundMap π _ = 0; rw [map_sub,map_add,ht,ht,ht,sub_self]⟩ = D.μ (φK a) (φK b) (φK P)) ∧
    ∀ {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [Infinite (C.pointsOver F)]
      {A : Type} [AddCommGroup A] (DF : SigmaExtension A F)
      (φ : C.pointsOver F →+ A) (_ : Function.Injective φ)
      (mark : C.pointsOver F) (_ : restrictPoints C.variety (fieldPointArrow K F) P = mark)
      (logF : A → ℂ) (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c))
      (baseMap : A →+ E) (_ : ∀ a, data.projC (logF a) = baseMap a)
      (_ : Function.Injective baseMap)
      (_ : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a),
    let p := mapFieldPoints (L := F) π
    ∃ κ : p.ker ≃+ Additive Fˣ, (∀ a, (κ.symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc) ∧
    ∃ (sF : C.pointsOver F → schemePoints T (Over.mk (fieldSpecMap K F))) (hsF : ∀ a, p (sF a) = a)
      (hμ : ∀ a b, κ ⟨sF a + sF b - sF (a+b), by
        change p _ = 0; rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ mark)),
      ∀ b, b ≠ 0 → b ≠ -mark →
        ∃ u : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C Uₐ,
          u ≫ vectorOpenMap C Uₐ = b.toMul ∧ u ≫ sT = (sF b).toMul := by

  intro inc
  obtain ⟨law,sq,_,_,mulC,κK,hiK⟩ := actionCommonKernel π rigid K comult
  obtain ⟨Uₐ,sT,hsT,selected,ground,tower⟩ := actionSelectedLineFull (C:=C) Vec e he s c g₂ data g₃ u rep D φK P
    inj compat sur originPt hA π log realize lift hq inc κK hiK sq mulC model heq
  refine ⟨κK,hiK,Uₐ,sT,hsT,selected,ground,?_⟩
  intro F _ _ _ _ _ A _ DF φ injF mark hm logF realizeF baseMap liftF emb baseF
  exact tower DF φ injF mark hm logF realizeF baseMap liftF emb baseF (actionKernel_mul π rigid law)
#print axioms actionSelectedRigidFull
end Q484.HeightFull

