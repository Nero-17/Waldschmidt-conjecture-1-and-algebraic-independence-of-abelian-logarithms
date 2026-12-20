import Q484.JointCrystal.ManyPairActualGeometry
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
theorem manyPairActualClassical (n d cc : ℕ) (hn : 1 ≤ n) (hd : 0 < d) (hdc : d ≤ cc) (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : K →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i))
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
    (fw : complexBallApproximation F),
    let B := manyPairVectorFamily M (fun i => markedShort (g₂ i) (g₃ i)) β q P
    Nonempty (ChainShiftJetGeometry cc (smoothR m) ((smoothR m)^132) ((smoothR m)^132)
      ((smoothR m)^132) (fun y => ratio (point (manyPairValid P y) (manyPairValues P B y)))) := by
  let D := fun i (σ : K →ₐ[ℚ] ℂ) => letI := σ.toRingHom.toAlgebra; (M i).archSource (family i σ)
  filter_upwards [manyPairActualGeometry n d cc hn hd hdc M g₂ g₃ D] with m price
  intro F _ _ _ dec _ β φ inj q hq P compat fw B
  have deq : dec = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst dec
  refine price F β φ inj q hq P compat ?_ fw
  intro w i
  let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : F →ₐ[K] ℂ := { w.embedding with commutes' := fun _ => rfl }
  exact (M i).archEmbed (family i σ) (g₃ i) (φ i) (inj i) (compat i) (deg i) τ
#print axioms manyPairActualClassical
end Q484.JointCrystal
