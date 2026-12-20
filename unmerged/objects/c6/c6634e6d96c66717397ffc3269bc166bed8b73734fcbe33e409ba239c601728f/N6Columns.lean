import Q484.HeightFull.RankStopWavePaperReduction
import Q484.HeightFull.RankStopWaveFinishMarked
import Q484.HeightFull.RankPickedSpan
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
local instance actualN6SectionColumnsLabFinite : ∀ i, Fintype (Labels (upperMarks (I:=I)) i) := modeLabelsFintype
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
noncomputable local instance (priority := high) actualN6SectionColumnsDecidable {B : Type} [Field B] [Algebra L B]
    (F : IntermediateField L B) : DecidableEq F := fun a b => Classical.propDecidable (a = b)
attribute [-instance] IntermediateField.instSMulSubtypeMem in
open Q484.HeightGrid.Direct IntermediateField
set_option synthInstance.maxHeartbeats 350000
open Q484.CompareFull.Split Q484.Signed.Direct Q484.PositiveSection Q484.JointCrystal
local instance torN6SectionColumnsPrime (p : Nat.Primes) : Fact p.val.Prime := ⟨p.property⟩
set_option maxRecDepth 8000
set_option synthInstance.maxSize 8192
attribute [local instance] Q484.JointCrystal.WindowTorus.group
variable (W : WeierstrassCurve.Affine ℤ) (p : Nat.Primes) (hW : W.Δ ≠ 0)
local notation "g₂W" => (algebraMap ℚ L ((W.c₄ : ℚ)/12))
local notation "g₃W" => (algebraMap ℚ L ((W.c₆ : ℚ)/216))
local notation "SW" => (markedShort g₂W g₃W)

open Q484.Height.MarkedUnit Q484.Height.IntegralTorus Q484.Height.MarkedProjectionData Q484.HeightComplex
open Q484.Curve Q484.Division
open scoped NumberField

open scoped TensorProduct
open Q484.Scales Q484.Mixed Topology
open Q484.JointCrystal
attribute [local instance] ActionJinModel.group ActionJinModel.comm
set_option synthInstance.maxHeartbeats 350000

open Q484.MovingCompare
local notation "Wp" => WeierstrassCurve.map W (Int.castRingHom ℚ_[p.val])
open MvPolynomial
local notation "Kbar" => AlgebraicClosure ℚ
theorem n6Columns
    (P : I → (W.map (Int.castRingHom ℚ)).Point)
    (q : (W.map (Int.castRingHom ℚ)).Point →+ ℚ_[p.val])
    (l : ℚ_[p.val]ˣ →* Multiplicative ℚ_[p.val])
    (R₀ : PowerSeries ℚ_[p.val])
    (h : (W.map (Int.castRingHom ℚ)).Point → ℚ_[p.val])
    (hh : BernardiNormalized (bernardiHeight (bernardiLogValue l) bernardiX
      (fun B => bernardiSum R₀ (q B))) h)
    (heights : AlgebraicIndependent ℚ
      (Sum.elim (fun i => q (P i)) (bernardiGridHeight h P))) :
      let G := (W.map (Int.castRingHom ℚ)).Point
      ∃ (B : LinearMap.BilinForm ℚ_[p.val] (ℚ_[p.val] ⊗[ℤ] G))
        (linear : (ℚ_[p.val] ⊗[ℤ] G) →ₗ[ℚ_[p.val]] ℚ_[p.val]),
      (∀ x y : G, B (1 ⊗ₜ[ℤ] x) (1 ⊗ₜ[ℤ] y) = heightPolar h x y) ∧
      (∀ x : G, linear (1 ⊗ₜ[ℤ] x) = q x) ∧
      ∀ {T F : Type} [Field T] [CharZero T] [Field F] [CharZero F]
        [Algebra F T] [Algebra.IsAlgebraic ℚ F] [IsScalarTower ℚ F T] [Algebra ℚ_[p.val] T],
        AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
          (fun z : PairIndex I => algebraMap ℚ_[p.val] T
            (heightPolar h (P z.val.1) (P z.val.2)))) ∧
        RankSpanStatement (F:=F) (T:=T) P q B linear := by
  obtain ⟨B,linear,hB,hlinear⟩ := rankTensorPolar hh q
  refine ⟨B,linear,hB,hlinear,?_⟩
  intro T F _ _ _ _ _ _ _ _
  let emb : ℚ_[p.val] →ₐ[ℚ] T :=
    { algebraMap ℚ_[p.val] T with commutes' := fun u => by simp }
  have hi := (heights.map' (f := emb) emb.injective).extendScalars F
  let reindex := Equiv.sumCongr (Equiv.refl I) (pairIndexEquiv I)
  have independent : AlgebraicIndependent F (Sum.elim (fun i => algebraMap ℚ_[p.val] T (q (P i)))
      (fun z : PairIndex I => algebraMap ℚ_[p.val] T (heightPolar h (P z.val.1) (P z.val.2)))) := by
    convert hi.comp _ reindex.injective using 1
    funext i
    cases i with
    | inl i => rfl
    | inr j => exact congrArg emb (bernardiGridHeight_apply h P j).symm
  refine ⟨independent,?_⟩
  unfold RankSpanStatement
  intro J _ _ _ pivot
  exact rankFineRestrictionSpan P (heightPolar h) q hh.polar.1 independent pivot
    (fun i => (1 : ℚ_[p.val]) ⊗ₜ[ℤ] P i) B linear
    (fun i j => hB (P i) (P j)) (fun i => hlinear (P i))

#print axioms n6Columns
end Q484.HeightFull

