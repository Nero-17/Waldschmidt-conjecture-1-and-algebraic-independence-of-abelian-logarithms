import Q484.SingleCrystal.CurveTowerOrders
import Q484.SingleCrystal.CurveChosenOrders
import Q484.SingleCrystal.ChainChosenTower
import Q484.JointCrystal.ManyNodeSplitUnit
open CategoryTheory.Limits
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height Q484.Division
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction weierstrassKernelUnits
open Filter Q484.Mixed Q484.Projection.ProjectiveChart
attribute [local instance] WindowTorus.group WindowTorus.comm

variable {K L : Type}
  [Field K] [NumberField K] [Field L] [Algebra K L] [IsGalois K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  [CharZero L] [DecidableEq K] (Wint : WeierstrassCurve.Affine ℤ) [Module.Finite ℤ (Wint.baseChange ℚ).Point] (W₀ : WeierstrassCurve.Affine K) [(Wint.baseChange K).IsElliptic]

open scoped TensorProduct
local notation "Idx81" => Fin (Module.finrank ℚ (ℚ ⊗[ℤ] WeierstrassCurve.Affine.Point (WeierstrassCurve.baseChange Wint ℚ)))
variable
  [Algebra K ℂ] [IsScalarTower K L ℂ]
  (reference : CurvePresentation W₀ L) (moving : CurvePresentation (Wint.baseChange K) L)

  (G : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G]
  [LocallyOfFiniteType G.hom]

local notation "d₀" => reference.betti
local notation "d₁" => moving.betti
local notation "B" => moving.A.variety
local notation "B₀" => reference.A.variety
local notation "b₀" => reference.b
local notation "b₁" => moving.b

local notation "El" => Point (WeierstrassCurve.baseChange (Wint.baseChange K) L)
local notation "BaseCoord" => moving.betti.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))




open Q484.SingleCrystal Q484.Smooth Q484.Tensor Q484.Compression Q484.MovingCompare Q484.General Q484.Scales
set_option maxHeartbeats 1800000
local instance towerDirectionPositive : Fact (0 < (1 : ℚ)) := ⟨one_pos⟩
set_option Elab.async false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency true
set_option maxRecDepth 8192
set_option synthInstance.maxSize 8192
local instance curveMarkDefPrimeFact (l : Nat.Primes) : Fact l.val.Prime := ⟨l.property⟩
open Q484.Criterion NumberField
open scoped TensorProduct
open Q484.Signed Module
local notation "Pts" => BernardiRationalPoints
open Q484.HeightFull
attribute [local instance] ActionMilneModel.hinc colFintype
open scoped Classical

open Q484.Height.MarkedProjection Q484.Height.ComplexFactor Q484.Arch Q484.Local Q484.HeightFull Q484.AddChange
open scoped NumberField Classical Matrix
attribute [local instance] modeLabelsFintype
set_option maxHeartbeats 15000000
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 16384
set_option backward.isDefEq.respectTransparency true
open Q484.FourierCut
universe uD uΓ uR uSha
noncomputable def windowDirectionMarks {T₀ : Type} [Field T₀] [CharZero T₀]
    {logUnit : T₀ˣ →* Multiplicative T₀} (chosen : WindowBernardiChoice Wint T₀ logUnit)
    (n : ℤ) (mult : ℕ) (t : Idx81 → T₀) : MarkIndex Idx81 (PairIndex Idx81) → T₀ :=
    scaledMarks (n : T₀)
      (fun i j => if j = 0 then chosen.Q (mult • (actualWindowBasis (Wint.baseChange ℚ) (Equiv.refl _)) i) else t i) (fun j : PairIndex Idx81 =>
        let x := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.1
        let y := mult • windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) j.val.2
        let den := fun z : Pts Wint => (Nat.sqrt (bernardiX z).den : T₀)
        bernardiUpperLog logUnit
          (den (x+y)*chosen.sigma x*chosen.sigma y/(den x*den y*chosen.sigma (x+y))) + t j.val.1 * chosen.Q (windowBernardiIncl (Wint.baseChange ℚ) (windowIntegralEquiv Wint) y))

noncomputable def windowDirectionPoints (mult : ℕ) : Idx81 → (Wint.baseChange K).Point :=
  fun i => Q484.Signed.toK Wint K (mult • Q484.Signed.windowBernardiLift (Wint.baseChange ℚ) (windowIntegralEquiv Wint) i)

end Q484.JointCrystal
