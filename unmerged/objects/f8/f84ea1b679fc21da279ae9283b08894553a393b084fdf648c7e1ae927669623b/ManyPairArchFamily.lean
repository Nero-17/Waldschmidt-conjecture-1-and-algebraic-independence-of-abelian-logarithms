import Q484.JointCrystal.ManyPairArchGrid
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
theorem manyPairArchFamily {S K : Type} [Fintype S] [Field K] [NumberField K]
    (M : Option S → ManyNodeVectorModel K) (g₂ g₃ : Option S → K)
    (deg : ∀ i, (M i).E.degree = 1)
    (family : ∀ i (σ : K →ₐ[ℚ] ℂ), letI := σ.toRingHom.toAlgebra; MarkedArchClassical (M i).E (M i).e (M i).s (M i).c (g₂ i)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ {G F : Type} [Field F] [NumberField F] [Algebra K F] [DecidableEq F]
    {N : ℕ} [NeZero N],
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
      (manyPairValues P (manyPairVectorFamily M W β q P) y)) i)‖ ≤ Real.exp (A*(1+Real.log N)) := by
  let D := fun i (σ : K →ₐ[ℚ] ℂ) => letI := σ.toRingHom.toAlgebra; (M i).archSource (family i σ)
  obtain ⟨A,ha,run⟩ := manyPairArchGrid M g₂ g₃ D
  refine ⟨A,ha,?_⟩
  intro G F _ _ _ dec N _ W β φ q hq P inj compat
  have deq : dec = Classical.typeDecidableEq F := Subsingleton.elim _ _
  subst dec
  apply run β φ q hq P
  intro w i
  let σ := (w.embedding.comp (algebraMap K F)).toRatAlgHom
  letI : Algebra K ℂ := σ.toRingHom.toAlgebra
  let τ : F →ₐ[K] ℂ := { w.embedding with commutes' := fun _ => rfl }
  exact (M i).archEmbed (family i σ) (g₃ i) (φ i) (inj i) (compat i) (deg i) τ

#print axioms manyPairArchFamily
end Q484.JointCrystal
