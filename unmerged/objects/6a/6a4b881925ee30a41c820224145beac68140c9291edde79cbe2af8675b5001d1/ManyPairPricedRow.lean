import Q484.JointCrystal.ManyPairActualRow
import Q484.SingleCrystal.ChainFinalHeights
import Q484.JointCrystal.ManyPairVectorFamily
import Q484.SingleCrystal.ChainVectorSection
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division Q484.Height Q484.Crystal WeierstrassCurve.Affine
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 5000000
set_option maxRecDepth 13000
set_option backward.isDefEq.respectTransparency false
open ManyNodeVectorModel
variable {K S Ω : Type} [Field K] [NumberField K] [Fintype S] [Field Ω]
open Filter Q484.Scales
theorem manyPairPricedRow (n : ℕ) (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (W : Option S → WeierstrassCurve.Affine Ω)
    (h : Ω → ℝ) (hh : ∀ x, 0 ≤ h x)
    (norm : ∀ (F : Type) [Field F] [NumberField F] (f : F →+* Ω) (x : F),
      h (f x) = affineHeight (fun _ : Unit => x))
    (H : ∀ i, (W i).Point → ℝ)
    (par : ∀ i x y, H i (x+y) + H i (x-y) = 2*H i x + 2*H i y)
    (h₀ : Option S → ℝ) (diff : ∀ i P, |h (markedX P) - 2 * H i P| ≤ h₀ i) :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    (f : F →+* Ω) (model : ∀ i, (((markedShort (g₂ i) (g₃ i)).baseChange F).map f).toAffine = W i)
    {G : Type} [NeZero (m^(2*n))]
    (β : ∀ i, killedBy (m^(2*n)) ((M i).A.pointsOver F) ≃+ ZMod (m^(2*n)) × ZMod (m^(2*n)))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy (m^(2*n)) ((markedShort (g₂ i) (g₃ i)).baseChange F).Point → killedBy (m^(2*n)) ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : G → ManyNodePoints (fun i => markedShort (g₂ i) (g₃ i)) F (m^(2*n)))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1]),
    let B := manyPairVectorFamily M (fun i => markedShort (g₂ i) (g₃ i)) β q P
    ∀ y, jointEnvelope (fun z => ∃ j, ratio (point (manyPairValid P y) (manyPairValues P B y)) j = z)
      ((smoothR m)^132) := by
  obtain ⟨C,hC,row⟩ := manyPairActualRow M g₂ g₃ W h hh norm H par h₀ diff
  filter_upwards [chainFinalHeights (2*n) 2 0 0 1 C C 0 hC hC le_rfl] with m price
  intro F _ _ _ _ f model G _ β φ inj q hq P compat B y
  exact (row F f model β φ inj q hq P compat y).mono (fun _ hz => hz)
    (price _ rfl).2.1
#print axioms manyPairPricedRow
end Q484.JointCrystal

