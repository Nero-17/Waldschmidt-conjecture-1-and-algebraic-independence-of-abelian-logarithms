import Q484.HeightFull.RankStopPreparedChoice
import Q484.HeightFull.RankStopToriReduced
open IsDedekindDomain
open Q484.HeightGrid.Direct Q484.Signed Q484.Main Q484.Readout Q484.Crystal
open Q484.HeightGrid
open NumberField IsLocalRing
open CategoryTheory.Limits
open Filter Q484.Criterion
open scoped Classical
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj CategoryTheory.Obj
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 13500000
set_option backward.isDefEq.respectTransparency true

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I]

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance actualToriChoiceLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
open Q484.Signed Q484.Stopping Q484.QuantTheta Q484.Perimeter IsLocalRing
open scoped CategoryTheory.Obj
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) actualToriChoiceDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
variable (D₀ : WeierstrassCurve.Affine ℤ)
local notation "modelTwo" => (algebraMap ℚ L ((D₀.c₄ : ℚ)/12))
local notation "modelThree" => (algebraMap ℚ L ((D₀.c₆ : ℚ)/216))
def rankStopToriChoice {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c : L)
    [(markedShort modelTwo modelThree).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort modelTwo modelThree).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort modelTwo modelThree).Point)
    (data : MarkedArchClassical E e t c modelTwo) (injΛ : Function.Injective data.Λ)
    [(((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ modelTwo) (algebraMap L ℂ modelThree)).Point)
    (lg : (markedShort modelTwo modelThree).Point → ℂ)
    (d order : ℕ) [GrpObj (Q484.Mixed.schemeTorus L Unit)]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (D : IntermediateField L K) [FiniteDimensional L D] : Prop :=
    let P := fun (_i : I) (j : Ku _i) => (Function.surjInv sur (points j.val) : A.points)
    ∃ (torus : PairIndex I → Over (Spec (.of L))) (_ : ∀ j, GrpObj (torus j))
      (_ : ∀ j, IsCommMonObj (torus j)) (torBase : ∀ j, torus j ⟶ A.variety)
      (_ : ∀ j, IsMonHom (torBase j))
      (polarData : ∀ (i : I) (j : Ku i), ActionPolarSource (torBase (labelPair i j)) e (-modelThree/4) (P i j))
      (G₀ : Over (Spec (.of L))) (_ : GrpObj G₀) (_ : IsCommMonObj G₀)
      (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
      (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
      (_ : ∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)) (_ : ∀ j, IsMonHom (v₀ ≫ Pi.π torus j))
      (_ : LocallyOfFiniteType G₀.hom),
    ∃ models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)),
      (∀ i j, (models i j).inc = (polarData i j).inc ∧ (models i j).Uₐ = actionPolarU A (P i j)) ∧
    letI : Algebra K ℂ := τK.toRingHom.toAlgebra
    letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
    ∃ identify : A.pointsOver K ≃+ ((markedShort modelTwo modelThree).baseChange K).Point,
      (∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) ∧
    let moveL := markedTransport (markedComplexCurve (F:=L) modelTwo modelThree)
    let proj₀ := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) modelTwo modelThree)
    let uni := move.symm.toAddMonoidHom.comp proj₀
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) modelTwo modelThree)).symm)
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (torBase (labelPair i j))
    ∃ (logF : ((markedShort modelTwo modelThree).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort modelTwo modelThree).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort modelTwo modelThree) ℂ a) ∧
      (∀ a b d, algebraMap ℂ ℂ ((DF.μ a b d).toMul : ℂ) =
        sigmaMultiply data.S (logF a) (logF b) (logF d)) ∧
      (∀ a, logF (φ (restrictPoints A.variety (fieldPointArrow L ℂ) a)) = lg (φ₀ a)) ∧
      (∀ a, φ (data.projC (logF a)) = a) ∧
    ∃ (κ : ∀ i j, (pc i j).ker ≃+ Additive ℂˣ)
      (sF : ∀ i j, A.pointsOver ℂ → schemePoints (torus (labelPair i j)) (Over.mk (fieldSpecMap L ℂ)))
      (hsF : ∀ i j a, pc i j (sF i j a) = a),
      ∃ (hi : ∀ i j a, ((κ i j).symm a).val.toMul = IntegralTorus.unitPoint L ℂ Unit (fun _ => a) ≫ (models i j).inc)
      (hμ : ∀ i j a b, κ i j ⟨sF i j a + sF i j b - sF i j (a+b), by
        change pc i j _ = 0
        rw [map_sub,map_add,hsF,hsF,hsF,sub_self]⟩ = DF.μ (φ a) (φ b) (φ (mark i j))),
      (∀ i j b, b ≠ 0 → b ≠ -mark i j →
        ∃ v : Over.mk (fieldSpecMap L ℂ) ⟶ vectorOpen A (models i j).Uₐ,
          v ≫ vectorOpenMap A (models i j).Uₐ = b.toMul ∧
          v ≫ actionMilneSection (models i j) = (sF i j b).toMul) ∧
    let q := fun j : PairIndex I => φ (mark j.val.1 ⟨j.val.2,j.property⟩)
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) modelTwo modelThree)).trans (markedTransport (markedComplexCurve (F:=K) modelTwo modelThree)).symm
    let exp := (markedTransport (markedComplexCurve (F:=K) modelTwo modelThree)).symm.toAddMonoidHom.comp proj
    let embL := complexPointEmbedding (markedShort modelTwo modelThree) K
    let logL := fun a => logF (ψ.symm (embL a))
    let z := fun j : PairIndex I => logL (weierstrassBasePoint (markedShort modelTwo modelThree) K (points j.val.2))
    let r := fun j : PairIndex I => mark j.val.1 ⟨j.val.2,j.property⟩
    let model := fun j : PairIndex I => models j.val.1 ⟨j.val.2,j.property⟩
    let embed := fun j : PairIndex I => rankArchValueEmbed (L:=K) DF (q j) (torBase j)
      (κ j.val.1 ⟨j.val.2,j.property⟩) (sF j.val.1 ⟨j.val.2,j.property⟩)
      (hsF j.val.1 ⟨j.val.2,j.property⟩) φ.toAddMonoidHom (hμ j.val.1 ⟨j.val.2,j.property⟩)
    let baseC := fun j => ψ.toAddMonoidHom.comp (DF.projection (q j))
    let value := fun j => DF.rankArchValue data.S logF (q j)
    let bad := fun j => rankArchChosenBad identify (r j)
    ∃ (hexp : Function.Surjective exp)
      (exactness : ∀ z, exp z = 0 ↔ ∃ k, data.Λ k = z),
    SigmaPeriods data.S data.Λ data.quasi ∧
    SlopeDisc data.S data.U₀ data.X data.Y data.ζ ⊤ ∧
    (∀ z, data.S z ≠ 0 → ∃ h, exp z = Point.some (data.X z) (data.Y z/2) h) ∧
    (∀ z, data.S z = 0 ↔ exp z = 0) ∧
    (∀ z : ℂ, ∃ a b : ℝ, z = a * data.Λ (1,0) + b * data.Λ (0,1)) ∧
    (∀ a, exp (logL a) = embL a) ∧
    (∀ a, logL (weierstrassBasePoint (markedShort modelTwo modelThree) K a) = lg a) ∧
    (∀ j, Function.Surjective (baseC j)) ∧
    (∀ j y, baseC j (embed j y) = embL (identify (mapFieldPoints (torBase j) y))) ∧
    (∀ j, value j 0 0 = 1) ∧
    (∀ j y w, exp w = baseC j y → value j y w ≠ 0) ∧
    (∀ j y w, exp w = baseC j y →
      ∀ a, value j y (w + data.Λ a) = value j y w * Complex.exp (-(data.quasi a * z j))) ∧
    (∀ j (a : Additive Kˣ), value j (embed j (Additive.ofMul (unitPoint L K Unit (fun _ => a) ≫ (model j).inc))) 0 =
      algebraMap K ℂ (a.toMul : K)) ∧
    (∀ (_ : PairIndex I) (_ : ℂ), Differentiable ℂ (fun _ : ℂ => (1 : ℂ))) ∧
    (∀ j y x v w, exp v = baseC j y → exp w = baseC j x →
      value j (y+x) (v+w) = value j y v * value j x w * 1) ∧
    (∀ j, (bad j).Finite) ∧
    (∀ j a, a ∉ bad j → ∃ u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) = a) ∧
    (∀ j (u : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ) w,
      identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ)) ∉ bad j →
      exp w = embL (identify (Additive.ofMul (u ≫ vectorOpenMap A (model j).Uₐ))) →
      value j (embed j (Additive.ofMul (u ≫ actionMilneSection (model j)))) w = sigmaInverse data.S w (z j)) ∧
    let incl := fun j => (model j).inc
    ∀ (extend : ActionRankMilneExtension L) (descend : ActionRankLimit L) (multiply : ActionRankMilneMultiplication)

    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (targets : Set ImageTarget) (targetsData : ∀ target ∈ targets, ProbeTargetData target)
    (ext : ∀ target ∈ targets, target.kirszbraun) (flux : fixedTerminalFlux targets)
    (seed : ∃ cost, (probeEuclideanTarget cost).ordinary)
    (roots : ∀ x : K, x ^ twistOrder prime = 1 → ∃ y : L, algebraMap L K y = x)
    (embK : K →+* Cp) (localMap : ℚ_[prime] →+* Cp)
    (S Δ : PairIndex I → ℚˣ) (Θ tq : PairIndex I → ℚ_[prime])
    (hΘ : ∀ j, Θ j ≠ 0)
    (small : ∀ j, ‖tq j‖ ≤ twistRadius prime)
    (normUnit : ∀ j, ‖((Δ j : ℚ) : ℚ_[prime]) / Θ j‖ = 1)
    (hv : markedPlace (embK.comp (algebraMap L K)) ≠ ⊥),
    ∃ (b : ℕ) (hb : 0 < b), b = 100*d^(2*order)*(2*order) ∧ ∃ coord : ∀ j, fieldRows (torus j) K → K,
      (∀ j (x : fieldRows (torus j) K) (t : Kˣ),
        coord j (x + Additive.ofMul (unitPoint L K Unit (fun _ => Additive.ofMul t) ≫ incl j)) =
          coord j x * (t : K)) ∧
      (∀ j (w : Over.mk (fieldSpecMap L K) ⟶ vectorOpen A (model j).Uₐ),
        w ≫ vectorOpenMap A (model j).Uₐ = fieldPointArrow L K ≫
          (Function.surjInv sur (points j.val.1) : A.points).toMul →
        coord j (Additive.ofMul (w ≫ actionMilneSection (model j))) =
          algebraMap L K (orbitUnitCast L (S j) : L)) ∧
    ∀ (mult : ℕ) (hm : 2 ≤ mult) (a : PairIndex I → ℤ)
      (poly : MvPolynomial (MarkIndex I (PairIndex I)) ℚ) (choice : MarkIndex I (PairIndex I) → ℤ)
      (x : MarkParam I (PairIndex I) → ℚ_[prime]),
    ∀
    (axisId : Fin E.degree) (degE : E.degree = 1) (hc : c ≠ 0)
    (hs : ∀ i, t i ≫ E.projection = standardMap A e i)
    (hζ : ∀ u, data.S u ≠ 0 → HasDerivAt data.ζ (-data.X u) u)
    (hΩmat : (twistPeriods data.Λ data.quasi).det = twistTau)
    (hI : ∃ y : L, y^2 = -1)
    (hr : 0 < order) (b₀ : ℕ) (A₀ α₁ : ℝ) (ha₁' : 0 < α₁) (hA : 0 ≤ A₀)
    (p₁ u₀' : ℕ) (hu₀ : 41 ≤ u₀') (a₀ : ℕ) (ha₁ : a₀+4 ≤ u₀')
    (hp : 1 ≤ p₁) 
    (chart : EllipticChart (Labels (upperMarks (I:=I))))
    (coeff : (Fin (2*order) → Col I (PairIndex I)) → ℚ) (hne : MvPolynomial.aeval (fun j => (choice j : ℂ)) poly ≠ 0)
    (read : ∀ y, continuousRationalFunctional ℂ coeff (markedSample order (twistPeriods data.Λ data.quasi).adjugate y) =
      (twistPeriods data.Λ data.quasi).adjugate.det ^ order * MvPolynomial.aeval y poly)


    (hb₀' : 2*order+59 ≤ b₀) (ha₀' : b₀+8 ≤ a₀)
    (hα : α₁ ≤ exponent (Fintype.card (Col I (PairIndex I))) (2*order))
    (L₁ : PsiAxis I → Type) [∀ i, Fintype (L₁ i)] (axis : Sigma L₁ ≃ PairIndex I) (z₀ : I → ℚ)

    (hD : D₀.Δ ≠ 0) (input : ∀ σ : L →+* ℂ, ∃ P, SignedPointPeriod ((D₀.map (Int.castRingHom L)).map σ) P)
    (heEmb : e ≫ projection (Fin 3) L = A.variety.hom)
    (image : Set.range e = ↑(vectorCubicSet ((markedShort (algebraMap ℚ L ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ L ((D₀.c₆ : ℚ)/216)))).a₄ ((markedShort (algebraMap ℚ L ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ L ((D₀.c₆ : ℚ)/216)))).a₆))
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple ((((markedShort (algebraMap ℚ L ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ L ((D₀.c₆ : ℚ)/216))).baseChange L).baseChange ℂ).toAffine), tripleToAffine ((((markedShort (algebraMap ℚ L ((D₀.c₄ : ℚ)/12)) (algebraMap ℚ L ((D₀.c₆ : ℚ)/216))).baseChange L).baseChange ℂ).toAffine) P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)

    (one : A₀ = 1) (hf : MvPolynomial.aeval (projectMarks x) poly = 0)
    (hsmall : ∀ i, ‖(z₀ i : ℚ_[prime])‖ ≤ ((prime:ℝ)^25)⁻¹) (hn : ∀ i, z₀ i ≠ 0)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ ((prime:ℝ)^39)⁻¹)
    (t₀ : I → L) (imag : L)
    (chosen :
      let place := markedPlace (embK.comp (algebraMap L K))
      letI : place.IsMaximal := (rankStopActualPlace prime (embK.comp (algebraMap L K))).1
      letI : place.LiesOver (Ideal.span {(prime : ℤ)}) := (rankStopActualPlace prime (embK.comp (algebraMap L K))).2.1
      let extra := Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (upperMarks (I:=I) i)
      ∃ c₀ : ℕ, extra ≤ c₀ ∧
      rankStopSectionJointSpec prime place data mult (Fintype.equivFin (Col I (PairIndex I))).symm chart exp t₀ imag
        (2*order*(labelExponent I+2)+1) b₀ (a₀-2) 1 order 1 extra c₀)
    (run :
      let place := markedPlace (embK.comp (algebraMap L K))
      letI : place.IsMaximal := (rankStopActualPlace prime (embK.comp (algebraMap L K))).1
      letI : place.LiesOver (Ideal.span {(prime : ℤ)}) := (rankStopActualPlace prime (embK.comp (algebraMap L K))).2.1
      let extra := Fintype.card (CurveBoxBlock I) + 15 * ∑ i, Fintype.card (upperMarks (I:=I) i)
      ∀ c₀ : ℕ, extra ≤ c₀ →
      rankStopSectionJointSpec prime place data mult (Fintype.equivFin (Col I (PairIndex I))).symm chart exp t₀ imag
        (2*order*(labelExponent I+2)+1) b₀ (a₀-2) 1 order 1 extra c₀ →
      rankStopSectionPointInputs D₀ data (markedShort modelTwo modelThree) exp hexp injΛ exactness G₀
      torBase u₀ v₀ sq identify points incl logL embed value order b D embK localMap
      (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
      hb mult hm a poly choice x τK axisId degE hc hs hζ hΩmat fw hI
      hr c₀ b₀ A₀ α₁ ha₁' hA p₁ u₀' hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀),
    RankStopWaveResult (twistPeriods data.Λ data.quasi) prime order poly choice x

theorem rankStopToriChoice_of_reduced {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c : L)
    [(markedShort modelTwo modelThree).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort modelTwo modelThree).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort modelTwo modelThree).Point)
    (data : MarkedArchClassical E e t c modelTwo) (injΛ : Function.Injective data.Λ)
    [(((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort modelTwo modelThree).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ modelTwo) (algebraMap L ℂ modelThree)).Point)
    (lg : (markedShort modelTwo modelThree).Point → ℂ)
    (d order : ℕ) [GrpObj (Q484.Mixed.schemeTorus L Unit)]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (D : IntermediateField L K) [FiniteDimensional L D]
    (run : rankStopToriReduced E e t c modelTwo modelThree prime Cp φ₀ sur points data injΛ u proj lg d order τK D) :
    rankStopToriChoice D₀ E e t c prime Cp φ₀ sur points data injΛ u proj lg d order τK D := by
  unfold rankStopToriReduced at run
  unfold rankStopToriChoice
  intro P
  refine Exists.imp (fun torus a1 => ?_) run
  refine Exists.imp (fun grp a2 => ?_) a1
  refine Exists.imp (fun comm a3 => ?_) a2
  refine Exists.imp (fun torBase a4 => ?_) a3
  refine Exists.imp (fun mon a5 => ?_) a4
  refine Exists.imp (fun polarData a6 => ?_) a5
  refine Exists.imp (fun G₀ a7 => ?_) a6
  refine Exists.imp (fun grp₀ a8 => ?_) a7
  refine Exists.imp (fun comm₀ a9 => ?_) a8
  refine Exists.imp (fun u₀ a10 => ?_) a9
  refine Exists.imp (fun v₀ a11 => ?_) a10
  refine Exists.imp (fun sq a12 => ?_) a11
  refine Exists.imp (fun hu a13 => ?_) a12
  refine Exists.imp (fun hv a14 => ?_) a13
  refine Exists.imp (fun fin a15 => ?_) a14
  refine Exists.imp (fun models₀ pair => ?_) a15
  refine And.imp_right (fun start => ?_) pair
  letI : Algebra K ℂ := τK.toRingHom.toAlgebra
  letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
  refine Exists.imp (fun witness1 h0 => ?_) start
  refine And.imp_right (fun h1 => ?_) h0
  refine Exists.imp (fun witness2 h2 => ?_) h1
  refine Exists.imp (fun witness3 h3 => ?_) h2
  refine And.imp_right (fun h4 => ?_) h3
  refine And.imp_right (fun h5 => ?_) h4
  refine And.imp_right (fun h6 => ?_) h5
  refine And.imp_right (fun h7 => ?_) h6
  refine Exists.imp (fun witness4 h8 => ?_) h7
  refine Exists.imp (fun witness5 h9 => ?_) h8
  refine Exists.imp (fun witness6 h10 => ?_) h9
  refine Exists.imp (fun witness7 h11 => ?_) h10
  refine Exists.imp (fun witness8 h12 => ?_) h11
  refine And.imp_right (fun h13 => ?_) h12
  refine Exists.imp (fun witness9 h14 => ?_) h13
  refine Exists.imp (fun witness10 h15 => ?_) h14
  refine And.imp_right (fun h16 => ?_) h15
  refine And.imp_right (fun h17 => ?_) h16
  refine And.imp_right (fun h18 => ?_) h17
  refine And.imp_right (fun h19 => ?_) h18
  refine And.imp_right (fun h20 => ?_) h19
  refine And.imp_right (fun h21 => ?_) h20
  refine And.imp_right (fun h22 => ?_) h21
  refine And.imp_right (fun h23 => ?_) h22
  refine And.imp_right (fun h24 => ?_) h23
  refine And.imp_right (fun h25 => ?_) h24
  refine And.imp_right (fun h26 => ?_) h25
  refine And.imp_right (fun h27 => ?_) h26
  refine And.imp_right (fun h28 => ?_) h27
  refine And.imp_right (fun h29 => ?_) h28
  refine And.imp_right (fun h30 => ?_) h29
  refine And.imp_right (fun h31 => ?_) h30
  refine And.imp_right (fun h32 => ?_) h31
  refine And.imp_right (fun h33 => ?_) h32
  intro incl extend descend multiply fw targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  have result := h33 extend descend multiply fw targets targetsData
    ext flux seed roots embK localMap S Δ Θ tq hΘ small normUnit hPlace
  refine Exists.imp (fun b h34 => ?_) result
  refine Exists.imp (fun hb h35 => ?_) h34
  refine And.imp_right (fun h36 => ?_) h35
  refine Exists.imp (fun coord h37 => ?_) h36
  refine And.imp_right (fun h38 => ?_) h37
  refine And.imp_right (fun h39 => ?_) h38
  intro mult hm a poly choice x axisId degE hc hs hζ hΩmat hI hr b₀ A₀ α₁ ha₁' hA
    p₁ ucost hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ _ axis z₀
    hD input heEmb image rep one hf hsmall hn hx t₀ imag chosen run₀
  apply h39 mult hm a poly choice x
  exact rankStopPreparedChoice D₀ data (markedShort modelTwo modelThree) _ witness9 injΛ witness10 G₀
    torBase u₀ v₀ sq witness1 points incl _ _ _ order b D embK localMap
    (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
    hb mult hm a poly choice x τK axisId degE hc hs hζ hΩmat fw hI
    hr b₀ A₀ α₁ ha₁' hA p₁ ucost hu₀ a₀ ha₁ hp chart coeff hne read hb₀' ha₀' hα L₁ axis z₀
    hD input heEmb image u rep one hf targets targetsData ext flux seed hsmall hn hx t₀ imag chosen run₀
#print axioms rankStopToriChoice_of_reduced
end Q484.HeightFull
