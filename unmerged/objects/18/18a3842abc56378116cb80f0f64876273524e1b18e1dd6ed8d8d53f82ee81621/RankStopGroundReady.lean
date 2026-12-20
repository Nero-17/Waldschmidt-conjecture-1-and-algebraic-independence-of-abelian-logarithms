import Q484.HeightFull.RankStopGroundTail
import Q484.HeightFull.RankStopAxisInjective
import Q484.HeightFull.RankStopReadyInput
import Q484.HeightFull.RankChosenGround
namespace Q484.HeightFull
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option Elab.async false
set_option maxHeartbeats 3600000
set_option backward.isDefEq.respectTransparency false

variable {L I : Type} [Field L] [NumberField L] [Fintype I] [LinearOrder I] {A : AbelianVariety L}
    (E : VectorExtension A) (e : A.variety.left ⟶ space (Fin 3) L) [IsClosedImmersion e]
    (he : e ≫ projection (Fin 3) L = A.variety.hom)
    (s : ∀ i, standardObject A e i ⟶ E.total)
    (hs : ∀ i, s i ≫ E.projection = standardMap A e i) (k : Fin E.degree) (R : I → E.points)

open Real WeierstrassCurve.Affine
open Q484.Crystal Q484.Height
open Q484.Height.MarkedProjection
open Q484.Height.ComplexFactor
variable [Nonempty I] 
local instance rankGroundReadyisionSequenceLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
local notation "Ku" => (upperMarks (I:=I))
local notation "Idx" => (I ⊕ (Bool × Fin 2))
set_option maxRecDepth 12000
set_option synthInstance.maxSize 8192
open Q484.Division IsDedekindDomain
open Q484.HeightDisk Q484.Height.MarkedUnit
open Q484.HeightGrid
variable [Algebra L ℂ]
open Q484.Scales Q484.Signed Filter
open Q484.Height.IntegralTorus
open Q484.Height.MarkedProjectionData
open Q484.CompareFull Q484.MovingCompare Q484.Readout Q484.Upper
open Q484.Main Q484.Curve
variable [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
local instance rankGroundReadyisionSequenceProjectionMon : IsMonHom E.projection :=
  isMonHom_of_additive E.projection E.additive
open Q484.Tensor Q484.Quant Q484.OnePlaceFull Q484.Smooth Q484.Arch Q484.Criterion
open Q484.Mixed Q484.TraceNext Q484.TraceFull Q484.Spectral Q484.General Q484.Corners Q484.Compression
open Q484.ChartPhysical Q484.FourierCut Q484.OneEquation Q484.TraceComplex Q484.ExtensionsFull
open scoped NumberField
open Q484.HeightFull.MarkedArchClassical
open CategoryTheory.Limits Q484.HeightComplex
set_option quotPrecheck false
local notation "labelPair" => (fun (i : I) (j : upperMarks i) => (⟨(i,j.val),j.property⟩ : PairIndex I))
noncomputable local instance (priority := high) rankGroundReadySequenceDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)

attribute [-instance] IntermediateField.instSMulSubtypeMem in
set_option maxHeartbeats 7200000 in
theorem rankStopGroundReady (g₂ g₃ : L) [(markedShort g₂ g₃).IsElliptic]
    (prime : ℕ) [Fact prime.Prime] (Cp : Type) [NontriviallyNormedField Cp] [CharZero Cp] [CompleteSpace Cp] [IsAlgClosed Cp]
    [IsUltrametricDist Cp] [NormedAlgebra ℚ_[prime] Cp]
    (φ₀ : A.points →+ (markedShort g₂ g₃).Point)
    (G : Over (Spec (.of L))) [GrpObj G] [IsCommMonObj G]
    (torus : PairIndex I → Over (Spec (.of L))) [∀ j, GrpObj (torus j)] [∀ j, IsCommMonObj (torus j)]
    (torBase : ∀ j, torus j ⟶ A.variety) [∀ j, IsMonHom (torBase j)]
    (G₀ : Over (Spec (.of L))) [GrpObj G₀] [IsCommMonObj G₀]
    (u₀ : G₀ ⟶ (∏ᶜ fun _ : I => A.variety)) (v₀ : G₀ ⟶ (∏ᶜ torus))
    (sq : IsPullback u₀ v₀ (fibreBaseArrow I A.variety) (fibreTupleArrow torBase))
    [∀ j, IsMonHom (u₀ ≫ Pi.π (fun _ : I => A.variety) j)] [∀ j, IsMonHom (v₀ ≫ Pi.π torus j)]
    (r₀ : G ⟶ G₀) (vE : G ⟶ ∏ᶜ fun _ : I => E.total)
    (joint : IsPullback r₀ vE u₀ (Pi.lift fun i => Pi.π (fun _ : I => E.total) i ≫ E.projection))
    [IsMonHom r₀] [∀ i, IsMonHom (vE ≫ Pi.π (fun _ : I => E.total) i)] 
    (place : Ideal (𝓞 L)) [place.IsMaximal] [place.LiesOver (Ideal.span {(prime : ℤ)})]
    (d r : ℕ) (timeA : ℝ) (idx : Fin d ≃ Col I (PairIndex I))
    (proj : ℂ →+ (markedShort (algebraMap L ℂ g₂) (algebraMap L ℂ g₃)).Point)
    (Λ : ℤ × ℤ →+ ℂ) (imag : L)
    {K : Type} [Field K] [Algebra L K] [IsGalois L K] [IsAlgClosed K] [Algebra K ℂ] [IsScalarTower L K ℂ]
    [LocallyOfFiniteType G₀.hom] [LocallyOfFiniteType A.variety.hom] [CharZero K]
    (D : IntermediateField L K) (b : ℕ) (hb : 0 < b) (θ : ℝ) (ht : 0 ≤ θ)
    (hexp : Function.Surjective ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm.toAddMonoidHom.comp proj)) (hinj : Function.Injective Λ)
    (exactness : ∀ z, ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm.toAddMonoidHom.comp proj) z = 0 ↔ ∃ k, Λ k = z)
    [(((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine.IsElliptic]
    (u : A.pointsOver ℂ ≃+ ((((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine).Point)
    (rep : ∀ y : A.pointsOver ℂ, ∃ P : ellipticTriple (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine, tripleToAffine (((markedShort g₂ g₃).baseChange L).baseChange ℂ).toAffine P = u y ∧
      ∃ (i : Fin 3) (hi : inChart (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i),
        ∀ j, P.val j = P.val i * affineCoord (L := ℂ) (K := L) (I := Fin 3) (y.toMul.left ≫ e) i hi j)
    (affData : ∀ {F : Type} [Field F] [NumberField F] [Algebra L F] [Algebra F ℂ] [IsScalarTower L F ℂ],
      ∃ aff : A.pointsOver F →+ ((markedShort g₂ g₃).baseChange F).Point, Function.Injective aff ∧
      (∀ a, markedX (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedX (φ₀ a))) ∧
      (∀ a, markedY (aff (restrictPoints A.variety (fieldPointArrow L F) a)) = algebraMap L F (markedY (φ₀ a))) ∧
      (∀ z x y h, aff z = .some x y h →
        ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1]))
    (identify : A.pointsOver K ≃+ Point ((markedShort g₂ g₃).baseChange K))
    (compatK : ∀ z x y h, identify z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum K) ∈ e ⁻¹ᵁ U L 2, pivotRatios e 2 z hy = ![x,y,1])
    (fw : ∀ (M : Type) [Field M] [NumberField M], complexBallApproximation M)
    (incl : ∀ j, IntegralTorus.schemeTorus L Unit ⟶ torus j)
    (heightE C₀ uCost C : ℝ)
    (hu : let w := max 157 (⌈timeA⌉₊+1) + 7
          ((w+w+50+130:ℕ):ℝ) ≤ uCost)
    (hC₀ : ((max 157 (⌈timeA⌉₊+1) + 7 +154+50:ℕ):ℝ) ≤ C₀) (hC : 1 ≤ C)

    (P : I → (markedShort g₂ g₃).Point)
    (compat : ∀ x, weierstrassBasePoint (markedShort g₂ g₃) K (φ₀ x) =
      identify (restrictPoints A.variety (fieldPointArrow L K) x))
    (quasi : ℤ × ℤ →+ ℂ) (Xcoord Ycoord ζ : ℂ → ℂ)
    (log : Point ((markedShort g₂ g₃).baseChange K) → ℂ)
    {Cplx : PairIndex I → Type} [∀ j, AddCommGroup (Cplx j)]
    (embed : ∀ j, fieldRows (torus j) K →+ Cplx j)
    (value : ∀ j, Cplx j → ℂ → ℂ)
    (axis₀ : ∀ j (m : Additive Kˣ), value j (embed j (Additive.ofMul (unitPoint L K Unit (fun _ => m) ≫ incl j))) 0 =
      algebraMap K ℂ (m.toMul : K))
    (ground : ∀ (R₀ : schemePoints G₀ (fieldSource L))
      (_ : ∀ i, φ₀ (markedGroundMap (u₀ ≫ Pi.π (fun _ : I => A.variety) i) R₀) = P i),
      ∃ Rstar : schemePoints G (fieldSource L), markedGroundMap r₀ Rstar = R₀ ∧
      ∀ (n₀ : ℕ) (_ : 2 ≤ n₀) (gamma : PairIndex I → ℂ),
      let zC := fun i => log (weierstrassBasePoint (markedShort g₂ g₃) K (P i))
      let tC := fun i => ζ (zC i) - 1 / (-2 * Xcoord (zC i) / Ycoord (zC i))
      ∀ (_ : ∀ j, Complex.exp (gamma j - tC j.val.1 * zC j.val.2) =
        value j (embed j (mapFieldPoints (v₀ ≫ Pi.π torus j)
          (restrictPoints G₀ (fieldPointArrow L K) R₀))) (zC j.val.1))
        (incMap : ∀ j, Additive Kˣ →+ fieldRows (torus j) K)
        (_ : ∀ j y, identify (mapFieldPoints (L:=K) (torBase j) y) = 0 ↔ ∃ z, incMap j z = y)
        (_ : ∀ j z, (incMap j z).toMul = unitPoint L K Unit (fun _ => z) ≫ incl j),
      rankStopGroundTail E e g₂ g₃ prime Cp φ₀ G torus torBase G₀ v₀ r₀ vE Rstar n₀ place d (2*r)
        timeA idx proj Λ imag D incl
        (twistStoppedVector (fun j : PairIndex I => j.val.1) (fun j => j.val.2) 1 (twistPeriods Λ quasi)
          (twistLiftColumns (fun i => n₀ • zC i) (fun i => n₀ • tC i)) (n₀ • gamma) 0)) :
    rankStopReadyInput (markedShort g₂ g₃)
      ((markedTransport (markedComplexCurve (F:=K) g₂ g₃)).symm.toAddMonoidHom.comp proj)
      Λ hexp hinj exactness G₀ A.variety torBase u₀ v₀ sq identify P incl quasi Xcoord Ycoord ζ log
      embed value r b prime D idx θ heightE C₀ uCost timeA C := by
  intro R₀ projStar n₀ hn₀ gamma zC sC row col V tC Ω bC w hγ incMap hex hinc seq q j growth
  obtain ⟨Rstar,hR,run⟩ := ground R₀ (rankChosenGround (markedShort g₂ g₃) u₀ identify φ₀ compat P R₀ projStar)
  obtain ⟨limit,models⟩ := run n₀ hn₀ gamma hγ incMap hex hinc
  intro scale nz sample fields fin normal shape
  have inj := rankStopAxisInjective incl embed value axis₀ incMap hinc
  refine ⟨(2:ℝ)^30*((2*d+2:ℕ) + ((2*(limit+2):ℕ):ℝ)), ?_⟩
  subst R₀
  exact rankStopDivisionReady E e g₂ g₃ prime Cp φ₀ G torus torBase G₀ u₀ v₀ sq r₀ vE joint
    Rstar n₀ place d (2*r) timeA idx proj Λ imag D fields seq _ θ w limit (fun i => (shape i).2)
    hb (by omega) growth sample scale hexp hinj exactness u rep @affData identify compatK fw incl incMap inj hex hinc
    heightE C₀ uCost C hu hC₀ hC (models scale ht)

#print axioms rankStopGroundReady
end Q484.HeightFull
