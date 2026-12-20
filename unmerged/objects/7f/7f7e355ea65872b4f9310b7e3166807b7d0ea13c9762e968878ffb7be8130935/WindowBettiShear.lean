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
noncomputable def windowShear {N : ℕ}
    (f : (I → ZMod N × ZMod N) →+ (PairIndex I → ZMod N)) :
    TorsionCoords I N ≃+ TorsionCoords I N where
  toFun z := (z.1,z.2 + f z.1)
  invFun z := (z.1,z.2 - f z.1)
  left_inv z := Prod.ext rfl (add_sub_cancel_right _ _)
  right_inv z := Prod.ext rfl (sub_add_cancel _ _)
  map_add' z y := by
    refine Prod.ext rfl ?_
    change z.2 + y.2 + f (z.1 + y.1) = z.2 + f z.1 + (y.2 + f y.1)
    rw [map_add]
    abel

theorem windowBettiResection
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
    (section' : ∀ t, (I → ZMod (N t) × ZMod (N t)) →+
      killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))))
    (hs : ∀ t x, (b t (section' t x)).1 = x) :
    ∃ f : ∀ t, (I → ZMod (N t) × ZMod (N t)) →+ (PairIndex I → ZMod (N t)),
      BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β (fun t => (b t).trans (windowShear (f t))) ∧
      ∀ t x, (b t).trans (windowShear (f t)) (section' t x) = (x,0) := by
  let f : ∀ t, (I → ZMod (N t) × ZMod (N t)) →+ (PairIndex I → ZMod (N t)) :=
    fun t => -((AddMonoidHom.snd _ _).comp ((b t).toAddMonoidHom.comp (section' t)))
  refine ⟨f, ⟨matchB.1, matchB.2.1, matchB.2.2.1, ?_⟩, ?_⟩
  · intro t z w hz
    have hzero : (b t z).1 = 0 := by
      rw [matchB.2.2.1,hz,show torsionProjection (N t) π (torsionProjection (N t) i w) = 0
        from Subtype.ext (zero w.val),map_zero]
    change (b t z).2 + f t (b t z).1 = _
    rw [hzero,map_zero,add_zero]
    exact matchB.2.2.2 t z w hz
  · intro t x
    refine Prod.ext (hs t x) ?_
    change (b t (section' t x)).2 + f t (b t (section' t x)).1 = 0
    rw [hs]
    exact add_neg_cancel _

#print axioms windowBettiResection
end Q484.JointCrystal
