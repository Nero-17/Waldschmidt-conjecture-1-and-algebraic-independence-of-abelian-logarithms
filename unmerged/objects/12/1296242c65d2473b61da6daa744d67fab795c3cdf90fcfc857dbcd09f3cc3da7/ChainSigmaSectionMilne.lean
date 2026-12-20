import Q484.SingleCrystal.ChainSigmaSectionFamily
import Q484.HeightFull.ActionSelectedTower
import Q484.HeightFull.MarkedCommonDescent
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
theorem chainSigmaSectionMilne [NumberField K] {I : Type} {J : I → Type}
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


    (rigid : ∀ i j, schemeTorus K Unit ≅ pullback (π i j) (1 : Over.mk (𝟙 _) ⟶ C.variety))
    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    [∀ i j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' i j from actionKernelIncl (π i j) (rigid i j))]
    (comult : actionKernelComult K)
    (models : ∀ i j, ActionMilneModel (π i j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    (heq : ∀ i j, actionKernelIncl (π i j) (rigid i j) = (models i j).inc) :
    let inc := fun i j => actionKernelIncl (π i j) (rigid i j)
    ∀ {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [Infinite (C.pointsOver F)]
      {A : Type} [AddCommGroup A] (DF : SigmaExtension A F)
      (φ : C.pointsOver F →+ A) (_ : Function.Injective φ)
      (mark : ∀ i, J i → C.pointsOver F) (_ : ∀ i j, restrictPoints C.variety (fieldPointArrow K F) (P i j) = mark i j)
      (logF : A → ℂ) (_ : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c))
      (baseMap : A →+ E) (_ : ∀ a, data.projC (logF a) = baseMap a)
      (_ : Function.Injective baseMap)
      (_ : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a),

    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ inc i j) ∧
      (∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))) ∧
      (∀ i j (g : F ≃ₐ[K] F) a, a ≠ 0 → a ≠ mark i j → a ≠ -mark i j →
        g • sF i j a = sF i j (g • a)) ∧
      (∀ i j a, a = 0 ∨ a = mark i j ∨ a = -mark i j →
        ∃ x, sF i j a = restrictPoints (T' i j) (fieldPointArrow K F) x) := by
  intro inc F _ _ _ _ _ A _ DF φ injF mark hm logF realizeF baseMap liftF emb baseF p
  have em : mark = fun i j => restrictPoints C.variety (fieldPointArrow K F) (P i j) :=
    funext fun i => funext fun j => (hm i j).symm
  subst mark
  obtain ⟨κK,Uₐ,sT,t,ht,hiK,_,_,chartK,_,tower⟩ :=
    actionSelectedTower (C:=C) Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA
      T' π log realize lift hq rigid comult models heq
  obtain ⟨κ,sF,hsF,hi,hμ,chartF⟩ :=
    tower DF φ injF _ hm logF realizeF baseMap liftF emb baseF
  refine ⟨κ,sF,hsF,hi,hμ,?_⟩
  letI := markedGroundInfinite φK sur originPt hA
  letI : ∀ i j, Mono (vectorOpenMap C (Uₐ i j)) := fun i j => actionVectorOpenMono C (Uₐ i j)
  refine chainSigmaSectionFamily P t sF (fun i j => vectorOpen C (Uₐ i j))
    (fun i j => vectorOpenMap C (Uₐ i j)) sT chartK chartF (fun i j => markedGroundMap (π i j))
    κK p κ inc hiK hi ht hsF (fun i j a b => D.μ (φK a) (φK b) (φK (P i j)))
    (fun i j a b => DF.μ (φ a) (φ b) (φ (restrictPoints C.variety (fieldPointArrow K F) (P i j)))) hμ ?_
  obtain ⟨_,baseK⟩ := markedSelfArchBase e g₂ g₃ u rep φK inj compat
  let f := u.trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃))
  let bm := f.symm.toAddMonoidHom.comp (markedMapPoint (algebraMap K ℂ) g₂ g₃)
  let jF := restrictPoints C.variety (fieldPointArrow K F)
  have gl (a : BK) : data.projC (log (φK a)) = baseMap (φ (jF a)) := by
    have hmark : data.projC (log (φK a)) = bm (φK a) := (f.eq_symm_apply).mpr (lift _)
    rw [hmark,show bm (φK a) = _ from baseK a,baseF]
    apply Additive.toMul.injective
    change fieldPointArrow K ℂ ≫ a.toMul = fieldTowerArrow K F ℂ ≫ fieldPointArrow K F ≫ a.toMul
    rw [← Category.assoc,fieldTowerArrow_comp]
  intro i j a b
  exact markedSectionAnalytic DF (φ.comp jF) baseMap data.projC data.h data.exactness logF liftF
    realizeF (algebraMap K ℂ) (fun x => (IsScalarTower.algebraMap_apply K F ℂ x).symm)
    (fun x => log (φK x)) gl (P i j) (fun x y => D.μ (φK x) (φK y) (φK (P i j)))
    (fun x y => realize _ _ _) a b
#print axioms chainSigmaSectionMilne
end Q484.HeightFull
