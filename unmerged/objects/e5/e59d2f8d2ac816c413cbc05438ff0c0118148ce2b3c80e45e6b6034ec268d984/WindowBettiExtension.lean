import Q484.JointCrystal.ActualColumnPool
import Q484.JointCrystal.CurveBoxChartDecode
import Q484.HeightComplex.MarkedFixedProjection
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Q484.JointCrystal
open Q484.Height
open Q484.Crystal Q484.Upper Q484.Stopping WeierstrassCurve.Affine Q484.Readout Q484.Geometry

attribute [open CategoryTheory.Limits Q484.HeightFull
set_option maxHeartbeats 2000000
set_option backward.isDefEq.respectTransparency true
variable
    (M : ℕ → Type) [∀ t, Field (M t)] [∀ t, Algebra K (M t)] [∀ t, Algebra (M t) L]
    [∀ t, IsScalarTower K (M t) L] (N : ℕ → ℕ) [∀ t, NeZero (N t)]
    (b₀ : schemePoints B₀ (Over.mk (fieldSpecMap K L)) ≃+ Point (W₀.baseChange L))
    (b₁ : schemePoints B (Over.mk (fieldSpecMap K L)) ≃+ Point (W.baseChange L))
    (i : (PairIndex I → Additive Lˣ) →+ ExtPts) (π : ExtPts →+ (I → El))
    (β₀ : ∀ t, killedBy (N t) (schemePoints B₀ (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (β : ∀ t, killedBy (N t) (schemePoints B (Over.mk (fieldSpecMap K (M t)))) ≃+ ZMod (N t) × ZMod (N t))
    (b : ∀ t, killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t)))) ≃+ TorsionCoords I (N t))
    (matchB : BettiMatch W W₀ d₀ d₁ G B B₀ M N b₀ b₁ i π β₀ β b)
    (t : ℕ)
include matchB in
theorem windowBettiProjection
    (base : I → schemePoints G (Over.mk (fieldSpecMap K (M t))) →+
      schemePoints B (Over.mk (fieldSpecMap K (M t))))
    (hb : ∀ z j, π (towerPoints K (M t) L G z) j = b₁ (towerPoints K (M t) L B (base j z)))
    (z : killedBy (N t) (schemePoints G (Over.mk (fieldSpecMap K (M t))))) (j : I) :
    base j z.val = ((β t).symm ((b t z).1 j)).val := by
  have he : β t (torsionProjection (N t) (base j) z) = (b t z).1 j := by
    rw [matchB.2.1,matchB.2.2.1]
    apply (d₁.basis (N t) (NeZero.ne _)).injective
    apply Subtype.ext
    exact (hb z.val j).symm
  rw [← he, AddEquiv.symm_apply_apply]
  rfl

#print axioms windowBettiProjection
end Q484.JointCrystal
