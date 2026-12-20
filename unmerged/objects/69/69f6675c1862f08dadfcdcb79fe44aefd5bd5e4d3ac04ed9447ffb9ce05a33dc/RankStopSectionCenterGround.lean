import Q484.HeightFull.RankStopSectionTransfer
import Q484.HeightFull.RankArchTowerFull
import Q484.HeightFull.RankStopSectionCenterBase
import Q484.HeightFull.RankStopSectionCenterChart
import Q484.HeightFull.FixedGroundUnitChoice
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
open Q484.Height.ComplexFactor Q484.Height.MarkedProjection
set_option maxRecDepth 16000
set_option synthInstance.maxSize 8192
theorem rankStopSectionCenterGround [NumberField K] {I : Type} [LinearOrder I] [Fintype I]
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
    (D : SigmaExtension (markedShort g₂ g₃).Point K) (φK : BK →+ (markedShort g₂ g₃).Point) (P : ∀ i, upperMarks i → BK)
    (inj : Function.Injective φK)
    (compat : ∀ z x y h, φK z = .some x y h →
      ∃ hy : (markedSelfEquiv C.variety z).toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U K 2,
        pivotRatios e 2 (markedSelfEquiv C.variety z) hy = ![x,y,1])
    (sur : Function.Surjective φK) (originPt : (markedShort g₂ g₃).Point) (hA : addOrderOf originPt = 0)
    (T' : ∀ i, upperMarks i → Over (Spec (.of K))) [∀ i j, GrpObj (T' i j)] [∀ i j, IsCommMonObj (T' i j)]
    (π : ∀ i j, T' i j ⟶ C.variety) [∀ i j, IsMonHom (π i j)]

    (log : (markedShort g₂ g₃).Point → ℂ) (realize : ∀ a b c, algebraMap K ℂ ((D.μ a b c).toMul : K) =
      sigmaMultiply data.S (log a) (log b) (log c))
    (lift : ∀ a, markedTransport (markedComplexCurve (F:=K) g₂ g₃) (u (data.projC (log a))) =
      markedMapPoint (algebraMap K ℂ) g₂ g₃ a)
    (hq : ∀ i j, φK (P i j) ≠ 0)


    [GrpObj (Q484.Mixed.schemeTorus K Unit)]
    (torusLaw : Q484.JointCrystal.CurveFieldTorusLaw K)
    (models : ∀ i j, ActionMilneModel (π i j) e
      (restrictPoints C.variety (fieldPointArrow K ℂ) (P i j)))
    {G₀ : Over (Spec (.of K))} [GrpObj G₀] [IsCommMonObj G₀]
    (R : schemePoints G₀ O) (b : I → (G₀ ⟶ C.variety)) [∀ i, IsMonHom (b i)]
    (f : ∀ i j, G₀ ⟶ T' i j) [∀ i j, IsMonHom (f i j)]
    (hf : ∀ i j, f i j ≫ π i j = b i)
    {points : I → (markedShort g₂ g₃).Point} (ind : LinearIndependent ℤ points)
    (labels : ∀ i j, φK (P i j) = points j.val)
    (base : ∀ i, φK (markedGroundMap (b i) R) = points i)
    (n : ℕ) (hn : 2 ≤ n) :
    let pr₀ := fun i j => markedGroundMap (π i j)
    let x₀ := fun i j => markedGroundMap (f i j) (n • R)
    ∃ (κ₀ : ∀ i j, (pr₀ i j).ker ≃+ Additive Kˣ)
      (s₀ : ∀ i j, C.points → schemePoints (T' i j) O)
      (hs₀ : ∀ i j a, pr₀ i j (s₀ i j a) = a)
      (Op : ∀ i, upperMarks i → C.variety.left.Opens)
      (sec : ∀ i j, vectorOpen C (Op i j) ⟶ T' i j)
      (units : ∀ i, upperMarks i → Kˣ),
    (∀ i j, sec i j ≫ π i j = vectorOpenMap C (Op i j)) ∧
    (∀ i j, Op i j = (models i j).Uₐ ∧ HEq (sec i j) (actionMilneSection (models i j))) ∧
    (∀ i j, ∃ v : O ⟶ vectorOpen C (Op i j), v ≫ vectorOpenMap C (Op i j) = (n • R).toMul ≫ b i ∧
      ((Additive.ofMul ((n • R).toMul ≫ f i j) : schemePoints (T' i j) O) -
        Additive.ofMul (v ≫ sec i j)).toMul = unitSections K Unit (fun _ => Additive.ofMul (units i j)) ≫ (models i j).inc) ∧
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
      (lawF : ∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) F a)
      (realizeF : ∀ a b c, algebraMap F ℂ ((DF.μ a b c).toMul : F) =
        sigmaMultiply data.S (logF a) (logF b) (logF c)),
    let p := fun i j => mapFieldPoints (L := F) (π i j)
    ∃ (κ : ∀ i j, (p i j).ker ≃+ Additive Fˣ)
      (sF : ∀ i j, C.pointsOver F → schemePoints (T' i j) (Over.mk (fieldSpecMap K F)))
      (hsF : ∀ i j a, p i j (sF i j a) = a),
      (∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ (models i j).inc) ∧
      ∃ hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change p i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j)),
      (∀ i j a, a ≠ 0 → a ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap K F) ⟶ vectorOpen C (Op i j),
          v ≫ vectorOpenMap C (Op i j) = a.toMul ∧ v ≫ sec i j = (sF i j a).toMul) ∧
      let tr := fun i j => restrictPoints (T' i j) (fieldPointArrow K F)
      let ext := restrictPoints C.variety (fieldPointArrow K F)
      (∀ i j, tr i j (x₀ i j) = mapFieldPoints (f i j) (n • restrictPoints G₀ (fieldPointArrow K F) R)) ∧
      (∀ i j a, ext (pr₀ i j a) = p i j (tr i j a)) ∧
      (∀ i j a, tr i j ((κ₀ i j).symm (Additive.ofMul a)).val =
        ((κ i j).symm (Additive.ofMul (Units.map (algebraMap K F).toMonoidHom a))).val) ∧
      (∀ i j, tr i j (s₀ i j (pr₀ i j (x₀ i j))) = sF i j (ext (pr₀ i j (x₀ i j)))) ∧
      ∀ (i : I) (j : upperMarks i) (h : SigmaPeriods data.S data.Λ data.quasi)
        (ex : ∀ z, uni z = 0 ↔ ∃ a, data.Λ a = z) (z w y : ℂ),
        algebraMap K ℂ (units i j : K) * sigmaInverse data.S z w = y →
        (DF.coordinates (complexPointEmbedding (markedShort g₂ g₃) F) uni data.S logF lawF realizeF h ex).value
          (φ (mark i j)) (((DF.sectionLift (φ (mark i j)) (p i j) (κ i j) (sF i j) (hsF i j) φ
            (hμ i j)).comp (mapFieldPoints (f i j))) (n • restrictPoints G₀ (fieldPointArrow K F) R)) z w = y := by
  obtain ⟨rigid,hmon,comult,_,heq⟩ := actionMilneFamily (C:=C) e g₂ g₃ u rep φK inj compat
    data.projC log lift P T' π torusLaw models
  letI := hmon
  obtain ⟨κK,Op,sec,t,ht,hiK,hπ,selected,chartK,hμK,tower⟩ := actionOrbitSelectedFull (C:=C)
    Vec e he s c g₂ data g₃ u rep D φK P inj compat sur originPt hA T' π log realize lift hq
    rigid comult models heq
  obtain ⟨units,hunit⟩ := fixedGroundUnitChoice T' π f (n • R) (fun i j => (models i j).inc)
    b hf (fun i j => vectorOpen C (Op i j)) (fun i j => vectorOpenMap C (Op i j)) sec P κK
    (fun i j a => by rw [← heq]; exact hiK i j a) t ht chartK (markedGroundUnitGood R b φK ind labels base n hn)
  intro pr₀ x₀
  refine ⟨κK,t,ht,Op,sec,units,hπ,selected,hunit,?_⟩
  intro F _ _ _ _ _ moveL proj move uni mark DF φ injF compatF logF lawF realizeF p
  obtain ⟨κ,sF,hsF,hi,hμ,chart⟩ := tower DF φ injF compatF logF lawF realizeF
  have hinc : ∀ i j a, ((κ i j).symm a).val.toMul = unitPoint K F Unit (fun _ => a) ≫ (models i j).inc :=
    fun i j a => by rw [← heq]; exact hi i j a
  refine ⟨κ,sF,hsF,hinc,hμ,chart,?_⟩
  intro tr ext
  let transfer := fun (i : I) (j : upperMarks i) =>
    letI := actionVectorOpenMono C (Op i j)
    have good := markedGroundUnitGood R b φK ind labels base n hn i
    have eq : pr₀ i j (x₀ i j) = markedGroundMap (b i) (n • R) := by
      apply Additive.toMul.injective
      change ((n • R).toMul ≫ f i j) ≫ π i j = (n • R).toMul ≫ b i
      rw [Category.assoc,hf]
    rankStopSectionTransfer (n • R) (f i j) (π i j) (models i j).inc
      (vectorOpenMap C (Op i j)) (sec i j) (κK i j) (t i j)
      (fun a => by rw [← heq]; exact hiK i j a) (κ i j) (sF i j) (hinc i j)
      (P i j) (chartK i j) (chart i j) (by
        change pr₀ i j (x₀ i j) ≠ 0 ∧ pr₀ i j (x₀ i j) ≠ P i j ∧ pr₀ i j (x₀ i j) ≠ -P i j
        rw [eq]
        exact ⟨good.1,good.2 j⟩)
  refine ⟨fun i j => ?_,fun i j => (transfer i j).2.1,fun i j => (transfer i j).2.2.1,
    fun i j => (transfer i j).2.2.2,?_⟩
  · rw [← map_nsmul (restrictPoints G₀ (fieldPointArrow K F))]
    exact (transfer i j).1
  intro i j h ex z w y center
  obtain ⟨v,hv,hu⟩ := hunit i j
  letI := actionVectorOpenMono C (Op i j)
  exact rankStopSectionCenterBase R (f i j) (π i j) (models i j).inc (sec i j) n (units i j) v hu
    (κ i j) (hinc i j) (sF i j) (hsF i j)
    (rankStopSectionCenterChart R b φK ind labels base n hn i j _ v hv _ (sF i j)
      (fun a nz _ neg => chart i j a nz neg))
    DF _ φ (hμ i j) _ uni data.S logF lawF realizeF h ex z w y center
#print axioms rankStopSectionCenterGround
end Q484.HeightFull

