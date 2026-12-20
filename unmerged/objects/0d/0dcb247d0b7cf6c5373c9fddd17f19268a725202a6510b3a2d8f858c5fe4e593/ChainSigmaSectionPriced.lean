import Q484.SingleCrystal.ChainSigmaSectionMilne
import Q484.SingleCrystal.ChainSigmaSectionUnit
import Q484.SingleCrystal.WindowLineSections
import Q484.HeightFull.ActionMilneRigid
import Q484.HeightFull.ActionMilneComult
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
theorem chainSigmaSectionPriced [NumberField K] {J : Type}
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : J → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : J → Over (Spec (.of K))) [∀ j, GrpObj (T' j)] [∀ j, IsCommMonObj (T' j)]
    (π : ∀ j, T' j ⟶ C.variety) [∀ j, IsMonHom (π j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ j, φK (P j) ≠ 0)


    [GrpObj (Q484.Mixed.schemeTorus K Unit)] [IsCommMonObj (Q484.Mixed.schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x * y) =
        Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x) * Q484.Mixed.schemeTorusPoints K R Unit (fun _ => y))
    (models : ∀ j, ActionMilneModel (π j) e (restrictPoints C.variety (fieldPointArrow K ℂ) (P j)))
    {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [Infinite (C.pointsOver F)]
    {A : Type} [AddCommGroup A] (DF : SigmaExtension A F)
    (φ : C.pointsOver F →+ A) (injF : Function.Injective φ)
    (logF : A → ℂ) (realizeF : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
      sigmaMultiply data.S (logF a) (logF b) (logF c))
    (baseMap : A →+ E) (liftF : ∀ a, data.projC (logF a) = baseMap a)
    (emb : Function.Injective baseMap)
    (baseF : ∀ a, baseMap (φ a) = restrictPoints C.variety (fieldTowerArrow K F ℂ) a) :
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' j from (models j).inc) := fun j => (models j).hinc
    let pole := fun j => restrictPoints C.variety (fieldPointArrow K F) (P j)
    ∃ (k : ∀ j, (mapFieldPoints (L:=F) (π j)).ker ≃+ Additive Fˣ)
      (sec : ∀ j, C.pointsOver F → schemePoints (T' j) (Over.mk (fieldSpecMap K F)))
      (right : ∀ j a, mapFieldPoints (π j) (sec j a) = a),
      (∀ j a, ((k j).symm a).val = curveTorusInjection F mul (models j).inc a) ∧
      (∀ j (a : C.variety.left), ∃ U : C.variety.left.Opens, a ∈ U ∧
        ∃ σ : openSource C.variety U ⟶ T' j, σ ≫ π j = openArrow C.variety U) ∧
      (∀ j (g : F ≃ₐ[K] F) a, a ≠ 0 → a ≠ pole j → a ≠ -pole j → g • sec j a = sec j (g • a)) ∧
      (∀ j a, a = 0 ∨ a = pole j ∨ a = -pole j →
        ∃ x, sec j a = restrictPoints (T' j) (fieldPointArrow K F) x) ∧
      (∀ j a b, algebraMap F ℂ ((k j ⟨sec j a + sec j b - sec j (a+b), by
        change mapFieldPoints (L:=F) (π j) _ = 0
        rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : F) =
          sigmaMultiply data.S (logF (φ a)) (logF (φ b)) (logF (φ (pole j)))) := by
  intro pole
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' j from (models j).inc) := fun j => (models j).hinc
  have law : CurveFieldTorusLaw K := by
    refine ⟨?_,fun F _ _ => mul F⟩
    intro F _ _
    have h := mul F 1 1
    rw [one_mul] at h
    exact mul_left_cancel (h.symm.trans (mul_one _).symm)
  choose rigid eq hmon _ using fun j => actionMilneRigid (π j) law e _ (models j)
  letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' j from actionKernelIncl (π j) (rigid j)) := hmon
  obtain ⟨κ,sF,hsF,hi,hμ,ordinary,exceptional⟩ :=
    chainSigmaSectionMilne (C:=C) (I:=J) (J:=fun _ => Unit) Vec e he s c g₂ data g₃ u rep D φK
      (fun j _ => P j) inj compat sur originPt hA (fun j _ => T' j) (fun j _ => π j)
      log realize lift (fun j _ => hq j) (fun j _ => rigid j) (actionMilneComult K law)
      (fun j _ => models j) (fun j _ => eq j) DF φ injF (fun j _ => pole j) (fun _ _ => rfl)
      logF realizeF baseMap liftF emb baseF
  refine ⟨fun j => κ j (),fun j => sF j (),fun j => hsF j (),?_,fun j => windowMilneSections (models j),
    fun j => ordinary j (),fun j => exceptional j (),?_⟩
  · intro j
    apply chainSigmaSectionUnit mul (models j).inc (π j) (κ j ())
    intro a
    rw [← eq j]
    exact hi j () a
  · intro j a b
    rw [hμ j () a b]
    exact realizeF _ _ _
#print axioms chainSigmaSectionPriced
end Q484.HeightFull
