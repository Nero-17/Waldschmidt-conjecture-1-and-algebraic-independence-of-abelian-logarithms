import Q484.JointCrystal.ManyPairArchFamily
import Q484.SingleCrystal.ChainFinalHeights
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Height.MarkedProjection Q484.Height.SigmaPeriods
open NumberField WeierstrassCurve.Affine Finset
open Q484.Geometry Q484.AddSection Q484.AddGraph
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra weierstrassAction
set_option maxHeartbeats 2400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false


open Q484.Projection.ProjectiveChart AlgebraicGeometry
set_option synthInstance.maxSize 8192
set_option synthInstance.maxHeartbeats 50000
open Filter Q484.Scales
theorem manyPairSymbolicArch (k : ℕ) {S K : Type} [Fintype S] [Field K] [NumberField K]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : K →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i)) :
    ∀ᶠ m : ℕ in atTop, ∀ {G F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [NeZero (m^k)],
    let N := m^k
    let W := fun i => markedShort (g₂ i) (g₃ i)
    ∀ (β : ∀ i, killedBy N ((M i).A.pointsOver F) ≃+ ZMod N × ZMod N)
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((W i).baseChange F))
    (q : ∀ i, killedBy N ((W i).baseChange F).Point → killedBy N ((M i).A.pointsOver F))
    (_ : ∀ i p, φ i (q i p).val = p.val)
    (P : G → ManyNodePoints W F N)
    (inj : ∀ i, Function.Injective (φ i))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2,
        Q484.AddChange.pivotRatios (M i).e 2 z hy = ![x,y,1]),
    ∀ (w : InfinitePlace F) y i, ‖w.embedding (ratio (point (manyPairValid P y)
      (manyPairValues P (manyPairVectorFamily M W β q P) y)) i)‖ ≤ Real.exp ((smoothR m)^132) := by
  obtain ⟨A,hA,run⟩ := manyPairArchFamily M g₂ g₃ deg family
  filter_upwards [chainFinalHeights k 2 0 0 1 A A 0 hA hA le_rfl] with m price
  intro G F _ _ _ _ _ N W β φ q hq P inj compat w y i
  exact (run β φ q hq P inj compat w y i).trans (Real.exp_le_exp.mpr (price _ rfl).2.1)

#print axioms manyPairSymbolicArch
end Q484.JointCrystal
