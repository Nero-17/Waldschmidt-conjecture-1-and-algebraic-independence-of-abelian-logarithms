import Q484.HeightComplex.FactorModeColumns
import Q484.JointCrystal.ActualColumnPool
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.HeightComplex.MarkedFixedProjection
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [local instance] weierstrassKernelAction
open Filter

variable {I K L : Type} [LinearOrder I] [Fintype I]
  [Field K]  [Field L] [Algebra K L] 
  [DecidableEq L] [Algebra L ℂ] [IsAlgClosed L]
  (W W₀ : WeierstrassCurve.Affine K)
  (d₀ : CurveBetti W₀ L) (d₁ : CurveBetti W L)
  [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
  (G B B₀ : Over (Spec (.of K))) [GrpObj G] [IsCommMonObj G] [GrpObj B] [IsCommMonObj B] [GrpObj B₀] [IsCommMonObj B₀]

local notation "El" => Point (W.baseChange L)
local notation "BaseCoord" => d₁.basis
local notation "ExtPts" => schemePoints G (Over.mk (fieldSpecMap K L))

open CategoryTheory.Limits Q484.HeightFull
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
theorem windowBettiReplace
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (zero : ∀ w, π (i w) = 0)
    (b' : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (rows : ∀ t z, (b' t z).1 = (b t z).1)
    (central : ∀ t z, (b t z).1 = 0 → b' t z = b t z) :
    BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b' := by
  refine ⟨matchB.1, matchB.2.1, fun t z => (rows t z).trans (matchB.2.2.1 t z), ?_⟩
  intro t z w hz
  have hzero : (b t z).1 = 0 := by
    rw [matchB.2.2.1,hz,show torsionProjection (N t) π (torsionProjection (N t) i w) = 0
      from Subtype.ext (zero w.val),map_zero]
  rw [central t z hzero]
  exact matchB.2.2.2 t z w hz

#print axioms windowBettiReplace
end Q484.JointCrystal
