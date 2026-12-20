import Q484.JointCrystal.ManyPairPricedRow
import Q484.SingleCrystal.ChainOmegaHeightPair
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
theorem manyPairHeightRow (n : ℕ) (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic] :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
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
  obtain ⟨h,hh,norm⟩ := chainAbsoluteHeight (AlgebraicClosure K)
  choose H D par diff using fun i => chainOmegaHeightAux (markedShort (g₂ i) (g₃ i)) h norm
    (chainAddSubHeight (markedShort (g₂ i) (g₃ i)))
  filter_upwards [manyPairPricedRow n M g₂ g₃ (fun i => (markedShort (g₂ i) (g₃ i)).baseChange
    (AlgebraicClosure K)) h hh norm H par D diff] with m row
  intro F _ _ _ _ G _ β φ inj q hq P compat B y
  let f : F →ₐ[K] AlgebraicClosure K := IsAlgClosed.lift
  have eq (i : Option S) :
      (((markedShort (g₂ i) (g₃ i)).baseChange F).map f.toRingHom).toAffine =
        (markedShort (g₂ i) (g₃ i)).baseChange (AlgebraicClosure K) := by
    change (WeierstrassCurve.map (WeierstrassCurve.map (markedShort (g₂ i) (g₃ i))
      (algebraMap K F)) f.toRingHom).toAffine = _
    have hf : f.toRingHom.comp (algebraMap K F) = algebraMap K (AlgebraicClosure K) :=
      RingHom.ext fun x => f.commutes x
    rw [WeierstrassCurve.map_map,hf]
    rfl
  exact row F f.toRingHom eq β φ inj q hq P compat y
#print axioms manyPairHeightRow
end Q484.JointCrystal

