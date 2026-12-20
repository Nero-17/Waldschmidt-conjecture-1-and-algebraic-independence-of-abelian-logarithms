import Q484.JointCrystal.ManyPairSampleAll
import Q484.JointCrystal.ManyPairSampleSize
import Q484.JointCrystal.ManyPairArchGrid
import Q484.JointCrystal.ManyPairFinite
import Q484.JointCrystal.ManyPairHeightRow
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
open Q484.MovingCompare Q484.Height.SigmaPeriods
open Filter Q484.Scales
theorem manyPairActualGeometry (n d cc : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (hdc : d ≤ cc) (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (D : Option S → (K →ₐ[ℚ] ℂ) → ArchGridsSource)
    [∀ i, (markedShort (g₂ i) (g₃ i)).IsElliptic] :
    ∀ᶠ m : ℕ in atTop, ∀ (F : Type) [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    [NeZero (m^(2*n))]
    (β : ∀ i, killedBy (m^(2*n)) ((M i).A.pointsOver F) ≃+ ZMod (m^(2*n)) × ZMod (m^(2*n)))
    (φ : ∀ i, (M i).A.pointsOver F →+ Point ((markedShort (g₂ i) (g₃ i)).baseChange F))
    (inj : ∀ i, Function.Injective (φ i))
    (q : ∀ i, killedBy (m^(2*n)) ((markedShort (g₂ i) (g₃ i)).baseChange F).Point → killedBy (m^(2*n)) ((M i).A.pointsOver F))
    (hq : ∀ i p, φ i (q i p).val = p.val)
    (P : (Fin d → ZMod (m^(2*n))) → ManyNodePoints (fun i => markedShort (g₂ i) (g₃ i)) F (m^(2*n)))
    (compat : ∀ i z x y h, φ i z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ (M i).e ⁻¹ᵁ U K 2, pivotRatios (M i).e 2 z hy = ![x,y,1])
    (emb : ∀ (w : InfinitePlace F) i, (D i (w.embedding.comp (algebraMap K F)).toRatAlgHom).Embed
      (M i) w.embedding (fun y => markedX (φ i y)))
    (fw : complexBallApproximation F),
    let B := manyPairVectorFamily M (fun i => markedShort (g₂ i) (g₃ i)) β q P
    Nonempty (ChainShiftJetGeometry cc (smoothR m) ((smoothR m)^132) ((smoothR m)^132)
      ((smoothR m)^132) (fun y => ratio (point (manyPairValid P y) (manyPairValues P B y)))) := by
  obtain ⟨A,ha,run⟩ := manyPairArchGrid M g₂ g₃ D
  filter_upwards [manyPairSampleSize n d cc hn hd, manyPairHeightRow n M g₂ g₃,
    manyPairFinite n M g₂ g₃, chainFinalHeights (2*n) 2 0 0 1 A A 0 ha ha le_rfl]
    with m sz row fin price
  intro F _ _ _ _ _ β φ inj q hq P compat emb fw B
  letI he : ∀ i, ((markedShort (g₂ i) (g₃ i)).baseChange F).IsElliptic := fun i => by
    letI : (markedShort (g₂ i) (g₃ i)).IsElliptic := inferInstance
    change ((markedShort (g₂ i) (g₃ i)).map (algebraMap K F)).IsElliptic
    exact ⟨by rw [WeierstrassCurve.map_Δ]; exact (markedShort (g₂ i) (g₃ i)).isUnit_Δ.map _⟩
  obtain ⟨b,hb,cost,bound⟩ := fin (he:=he) β φ inj compat q hq P
  refine ⟨manyPairSampleAll (m:=m) (n:=n) (d:=d) _ fw sz.1 hdc sz.2
    (row F β φ inj q hq P compat) ?_ b hb cost bound (hd.trans_le hdc)⟩
  intro v y i
  exact (run β φ q hq P emb v y i).trans (Real.exp_le_exp.mpr (price _ rfl).2.1)
#print axioms manyPairActualGeometry
end Q484.JointCrystal
