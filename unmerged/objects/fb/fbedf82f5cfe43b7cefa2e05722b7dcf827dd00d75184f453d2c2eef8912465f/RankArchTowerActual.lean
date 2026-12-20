import Q484.HeightComplex.RankArchComplexLog
import Q484.HeightComplex.RankArchTowerSelected
import Q484.HeightFull.RankArchMilneChart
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
theorem rankArchTowerActual [NumberField K] {I : Type} {J : I → Type}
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
    (models : ∀ i j, ActionMilneModel (π i j) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    (heq : ∀ i j, actionKernelIncl (π i j) (rigid i j) = (models i j).inc) :
    let moveL := markedTransport (markedComplexCurve (F:=K) g₂ g₃)
    let proj := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let mark := fun i j => restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)
    let p := fun i j => mapFieldPoints (L := ℂ) (π i j)
    ∃ (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
      (∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d)) ∧
      (∀ a, logF (φ (restrictPoints C.variety (fieldPointArrow K ℂ) a)) = log (φK a)) ∧
      (∀ a, φ (data.projC (logF a)) = a) ∧
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, C.pointsOver ℂ → schemePoints (T' i j) (Over.mk (fieldSpecMap K ℂ)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K ℂ Unit (fun _ => a) ≫ (models i j).inc) ∧
      (∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))) ∧
      ∀ i j b, b ≠ 0 → b ≠ mark i j → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap K ℂ) ⟶ vectorOpen C (models i j).Uₐ,
          v ≫ vectorOpenMap C (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul := by
  intro moveL proj move uni φ mark p
  obtain ⟨compatF,logF,DF,lawF,realizeF,same⟩ :=
    rankArchComplexLog Vec e s c g₂ g₃ data u rep φK inj compat log lift
  obtain ⟨_,Uₐ,sT,_,_,_,_,selected,_,_,tower⟩ :=
    rankArchTowerSelected (C:=C) Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA
      T' π log realize lift hq rigid comult models heq
  obtain ⟨κ,sF,hsF,hi,hμ,chart⟩ :=
    tower (F:=ℂ) DF φ.toAddMonoidHom φ.injective compatF logF lawF realizeF
  refine ⟨logF,DF,lawF,realizeF,same,?_,κ,sF,hsF,?_,hμ,?_⟩
  · intro a
    let f := markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)
    change f.symm (proj (logF a)) = a
    apply f.symm_apply_eq.mpr
    rw [show proj (logF a) = move (complexPointEmbedding (markedShort g₂ g₃) ℂ a) from
      move.symm_apply_eq.mp (lawF a)]
    apply markedPoint_unique two_ne_zero
    · rw [map_eq_zero_iff _ move.injective,map_eq_zero_iff _ f.injective,
        map_eq_zero_iff _ (complexPointEmbedding_injective _ _)]
    · unfold move f
      rw [markedTransport_x,markedTransport_x]
      cases a <;> rfl
    · unfold move f
      rw [markedTransport_y,markedTransport_y]
      cases a <;> rfl
  · intro i j a
    rw [← heq]
    exact hi i j a
  · exact fun i j => rankArchMilneChart (π i j) (models i j) (Uₐ i j) (sT i j)
      (selected i j) (sF i j) (chart i j)

#print axioms rankArchTowerActual
end Q484.HeightFull
