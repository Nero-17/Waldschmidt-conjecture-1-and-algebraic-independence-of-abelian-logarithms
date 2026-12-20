import Q484.HeightFull.N6SpreadBase
import Q484.HeightFull.RankStopActualReferences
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
local instance actualReducedLabFiniteN6 : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualReducedDecidableN6 {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
def rankStopToriReducedN6 {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c : L)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point)
    (data : MarkedArchClassical E e t c g₂) (injΛ : Function.Injective data.Λ)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (d order : ℕ) [GrpObj (Q484.Mixed.schemeTorus L Unit)]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (D : IntermediateField L K) [FiniteDimensional L D] : Prop :=
    let P := fun (_i : I) (j : Ku _i) => (Function.surjInv sur (points j.val) : A.points)
    ∃ (torus : PairIndex I → Over (Spec (.of L))) (_ : ∀ j, GrpObj (torus j))
      (_ : ∀ j, IsCommMonObj (torus j)) (torBase : ∀ j, torus j ⟶ A.variety)
      (_ : ∀ j, IsMonHom (torBase j))
      (polarData : ∀ (i : I) (j : Ku i), ActionPolarSource (torBase (labelPair i j)) e (-g₃/4) (P i j))
      (G₀ : Over (Spec (.of L))) (_ : GrpObj G₀) (_ : IsCommMonObj G₀)
      (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
      (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
      (_ : ∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)) (_ : ∀ j, IsMonHom (v₀ ≫ Pi.π torus j))
      (_ : LocallyOfFiniteType G₀.hom),
    ∃ models : ∀ (i : I) (j : Ku i), ActionMilneModel (torBase (labelPair i j)) e (restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)),
      (∀ i j, (models i j).inc = (polarData i j).inc ∧ (models i j).Uₐ = actionPolarU A (P i j)) ∧
    letI : Algebra K ℂ := τK.toRingHom.toAlgebra
    letI : IsScalarTower L K ℂ := IsScalarTower.of_algebraMap_eq (fun x => (τK.commutes x).symm)
    ∃ identify : A.pointsOver K ≃+ ((markedShort g₂ g₃).baseChange K).Point,
      (∀ z x y h, identify z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]) ∧
    let moveL := markedTransport (markedComplexCurve (F:=L) g₂ g₃)
    let proj₀ := moveL.toAddMonoidHom.comp (u.toAddMonoidHom.comp data.projC)
    let move := markedTransport (markedComplexCurve (F:=ℂ) g₂ g₃)
    let uni := move.symm.toAddMonoidHom.comp proj₀
    let φ := u.trans (moveL.trans (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).symm)
    let mark := fun i j => restrictPoints A.variety (fieldPointArrow L ℂ) (P i j)
    let pc := fun i j => mapFieldPoints (L := ℂ) (torBase (labelPair i j))
    ∃ (logF : ((markedShort g₂ g₃).baseChange ℂ).Point → ℂ)
      (DF : SigmaExtension ((markedShort g₂ g₃).baseChange ℂ).Point ℂ),
      (∀ a, uni (logF a) = complexPointEmbedding (markedShort g₂ g₃) ℂ a) ∧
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
    let ψ := (markedTransport (vectorGridShort (L:=ℂ) g₂ g₃)).trans (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm
    let exp := (markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm.toAddMonoidHom.comp proj
    let embL := complexPointEmbedding (markedShort g₂ g₃) K
    let logL := fun a => logF (ψ.symm (embL a))
    let z := fun j : PairIndex I => logL (weierstrassBasePoint (markedShort g₂ g₃) K (points j.val.2))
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
    (∀ a, logL (weierstrassBasePoint (markedShort g₂ g₃) K a) = lg a) ∧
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
    ∀ (spread : ActionRankSpread L) (multiply : ActionRankMilneMultiplication)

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
    rankStopSectionRoots (markedShort g₂ g₃) exp data.Λ hexp injΛ exactness G₀ A.variety
      torBase u₀ v₀ sq identify points incl data.quasi data.X data.Y data.ζ logL embed value order b D embK localMap
      (fun j => ((S j : ℚ) : ℚ_[prime])) (fun j => ((Δ j : ℚ) : ℚ_[prime])) Θ tq coord
      hb mult hm a poly choice x τK →
    RankStopWaveResult (twistPeriods data.Λ data.quasi) prime order poly choice x

theorem rankStopToriReduced_of_resultN6 {A : AbelianVariety L} (E : VectorExtension A)
    (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (t : ∀ i, standardObject A e i ⟶ E.total) (c : L)
    (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp] [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point) (sur : Function.Surjective φ₀)
    (points : I → (markedShort g₂ g₃).Point)
    (data : MarkedArchClassical E e t c g₂) (injΛ : Function.Injective data.Λ)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).IsElliptic]
    (u : A.pointsOver ℂ ≃+ (((markedShort g₂ g₃).baseChange L).baseChange ℂ).Point)
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (lg : (markedShort g₂ g₃).Point → ℂ)
    (d order : ℕ) [GrpObj (Q484.Mixed.schemeTorus L Unit)]
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [CharZero K] (τK : K →ₐ[L] ℂ)
    (D : IntermediateField L K) [FiniteDimensional L D]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (hg₂ : ∃ a : ℚ, g₂ = algebraMap ℚ L a)
    (hg₃ : ∃ a : ℚ, g₃ = algebraMap ℚ L a)
    (hp : ∀ i, ∃ a b : ℚ, markedX (points i) = algebraMap ℚ L a ∧
      markedY (points i) = algebraMap ℚ L b)
    (image : Set.range e = ↑(vectorCubicSet (markedShort g₂ g₃).a₄ (markedShort g₂ g₃).a₆))
    (uniform : RankMilneRealUniformization)
    (descent : ActionSubReferences L K)
    (complement : ActionComplement L) (inverse : ActionIsogenyInverse L)
    (lower : ∀ (B : AbelianVariety L) (R : B.points), ActionCDLower B R K)
    (hd : 0 < d)
    (run : rankStopToriResultN6 E e t c g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D) :
    rankStopToriReducedN6 E e t c g₂ g₃ prime Cp φ₀ sur points data injΛ u proj lg d order τK D := by
  unfold rankStopToriResultN6 at run
  unfold rankStopToriReducedN6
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
  intro incl spread multiply fw
  exact rankStopActualReferences (A:=A) e he τK g₂ g₃ points hg₂ hg₃ hp image witness1 h0.left
    uniform descent complement inverse lower hd (h33 spread multiply fw)

#print axioms rankStopToriReduced_of_resultN6
end Q484.HeightFull



