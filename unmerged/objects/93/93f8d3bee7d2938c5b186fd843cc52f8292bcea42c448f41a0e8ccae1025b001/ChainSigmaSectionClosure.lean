import Q484.SingleCrystal.ChainSigmaSectionPriced
import Q484.SingleCrystal.ChainSigmaSectionCast
import Q484.SingleCrystal.ChainSigmaCanonical
import Q484.JointCrystal.CurvePureTower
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
open Q484.Height.SigmaPeriods
set_option maxRecDepth 12000
theorem chainSigmaSectionClosure [NumberField K] {J : Type} (M : ManyNodeVectorModel K)
    (he : M.e ≫ projection (Fin 3) K = M.A.variety.hom) (g₂ : K)
    (data : MarkedArchClassical M.E M.e M.s M.c g₂)
    (g₃ : K) [(((markedShort g₂ g₃).baseChange K).baseChange ℂ).toAffine.IsElliptic]
    (u : M.A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange K).baseChange ℂ).Point)
    (rep : ∀ y : M.A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange K).baseChange ℂ),
      tripleToAffine (((markedShort g₂ g₃).baseChange K).baseChange ℂ) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := K) (I := Fin 3) (y.toMul.left ≫ M.e) i hi j)
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : (schemePoints M.A.variety O) →+ (markedShort g₂ g₃).Point) (P : J → (schemePoints M.A.variety O))
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv M.A.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 (markedSelfEquiv M.A.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : J → Over (Spec (.of K))) [∀ j, GrpObj (T' j)] [∀ j, IsCommMonObj (T' j)]
    (π : ∀ j, T' j ⟶ M.A.variety) [∀ j, IsMonHom (π j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ j, φK (P j) ≠ 0)


    [GrpObj (Q484.Mixed.schemeTorus K Unit)] [IsCommMonObj (Q484.Mixed.schemeTorus K Unit)]
    (mul : ∀ (R : Type) [CommRing R] [Algebra K R] (x y : Rˣ),
      Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x * y) =
        Q484.Mixed.schemeTorusPoints K R Unit (fun _ => x) * Q484.Mixed.schemeTorusPoints K R Unit (fun _ => y))
    (models : ∀ j, ActionMilneModel (π j) M.e (restrictPoints M.A.variety (fieldPointArrow K ℂ) (P j)))
    {F : Type} [Field F] [Algebra K F] [Algebra F ℂ] [IsScalarTower K F ℂ] [CharZero F] [DecidableEq F]
    (d : CurveBetti (markedShort g₂ g₃) F)
    (b : M.A.pointsOver F ≃+ Point ((markedShort g₂ g₃).baseChange F))
    (comp : ∀ z x y h, b z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M.e ⁻¹ᵁ U K 2,
        pivotRatios M.e 2 z hy = ![x,y,1])
    (aff : ∀ z, data.S z ≠ 0 → ∃ he, d.exp z = Point.some (data.X z) (data.Y z/2) he)
    (hΛ : d.Λ = data.Λ) :
    let logF := fun a => Function.invFun d.exp (complexPointEmbedding (markedShort g₂ g₃) F a)
    letI : ∀ j, IsMonHom (show Q484.Mixed.schemeTorus K Unit ⟶ T' j from (models j).inc) := fun j => (models j).hinc
    let pole := fun j => restrictPoints M.A.variety (fieldPointArrow K F) (P j)
    ∃ (k : ∀ j, (mapFieldPoints (L:=F) (π j)).ker ≃+ Additive Fˣ)
      (sec : ∀ j, M.A.pointsOver F → schemePoints (T' j) (Over.mk (fieldSpecMap K F)))
      (right : ∀ j a, mapFieldPoints (π j) (sec j a) = a),
      (∀ j a, ((k j).symm a).val = curveTorusInjection F mul (models j).inc a) ∧
      (∀ j (a : M.A.variety.left), ∃ U : M.A.variety.left.Opens, a ∈ U ∧
        ∃ σ : openSource M.A.variety U ⟶ T' j, σ ≫ π j = openArrow M.A.variety U) ∧
      (∀ j (g : F ≃ₐ[K] F) a, a ≠ 0 → a ≠ pole j → a ≠ -pole j → g • sec j a = sec j (g • a)) ∧
      (∀ j a, a = 0 ∨ a = pole j ∨ a = -pole j →
        ∃ x, sec j a = restrictPoints (T' j) (fieldPointArrow K F) x) ∧
      (∀ j a a₂, algebraMap F ℂ ((k j ⟨sec j a + sec j a₂ - sec j (a+a₂), by
        change mapFieldPoints (L:=F) (π j) _ = 0
        rw [map_sub,map_add,right,right,right,sub_self]⟩).toMul : F) =
          sigmaMultiply data.S (logF (b a)) (logF (b a₂)) (logF (b (pole j)))) := by
  intro logF
  let W := markedShort g₂ g₃
  have zeros : ∀ z, data.S z = 0 ↔ d.exp z = 0 := by
    intro z
    rw [d.exactness,hΛ,data.hz,data.exactness]
  obtain ⟨ρ,law,cast⟩ := M.chainSigmaSectionCast data g₃ b.toAddMonoidHom b.injective comp d.exp d.hexp aff zeros
  have coords := gridAffineXY W d.exp aff zeros
  have ode : ∀ z, data.S z ≠ 0 → deriv data.Y z = 6 * data.X z ^ 2 - algebraMap F ℂ (algebraMap K F g₂) / 2 := by
    rw [← IsScalarTower.algebraMap_apply K F ℂ]
    exact data.ode
  have sigma : SigmaPeriods data.S d.Λ data.quasi := by rw [hΛ]; exact data.h
  obtain ⟨DF,realizeF⟩ := chainSigmaCanonical sigma data.disc (complexPointEmbedding W F)
    d.exp d.exactness zeros logF (fun _ => Function.rightInverse_invFun d.hexp _) (algebraMap K F g₂)
    (gridAffineX W) (gridAffineY W) (fun a z h hn => (coords a z h hn).2.1)
    (fun a z h hn => (coords a z h hn).2.2) ode
  let baseMap := ρ.symm.toAddMonoidHom.comp (complexPointEmbedding W F)
  have liftF (a) : data.projC (logF a) = baseMap a := by
    apply ρ.injective
    rw [law]
    exact (Function.rightInverse_invFun d.hexp _).trans (ρ.apply_symm_apply _).symm
  have baseF (a) : baseMap (b a) = restrictPoints M.A.variety (fieldTowerArrow K F ℂ) a :=
    (ρ.symm_apply_eq).mpr (cast a).symm
  letI := markedGroundInfinite φK sur originPt hA
  letI : Infinite (M.A.pointsOver F) := Infinite.of_injective _ (fieldPoints_injective K F M.A.variety)
  exact chainSigmaSectionPriced M.E M.e he M.s M.c g₂ data g₃ u rep D φK P inj compat sur originPt hA
    T' π log realize lift hq mul models DF b.toAddMonoidHom b.injective logF realizeF baseMap liftF
    (ρ.symm.injective.comp (complexPointEmbedding_injective W F)) baseF
#print axioms chainSigmaSectionClosure
end Q484.HeightFull
