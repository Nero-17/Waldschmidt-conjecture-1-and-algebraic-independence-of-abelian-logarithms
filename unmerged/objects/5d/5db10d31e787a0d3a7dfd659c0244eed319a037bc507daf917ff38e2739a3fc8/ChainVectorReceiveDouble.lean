import Q484.SingleCrystal.ChainVectorDouble
import Q484.SingleCrystal.ChainVectorReceiveRows
namespace Q484.JointCrystal
open NumberField CategoryTheory AlgebraicGeometry Q484.Geometry Q484.AddSection Q484.AddGraph
open Q484.Local Q484.AddChange Q484.Projection.ProjectiveChart Q484.Height.MarkedProjection
open Q484.HeightFull Q484.Division IsDedekindDomain
open scoped CategoryTheory.MonObj Classical
attribute [local instance] sectionAlgebra
set_option maxHeartbeats 3700000
set_option backward.isDefEq.respectTransparency false
open Q484.Height.SigmaPeriods Q484.Height Q484.Crystal WeierstrassCurve.Affine
noncomputable section
variable {K : Type} [Field K] [NumberField K]
namespace ManyNodeVectorModel
variable {I : Type} [Fintype I] [LinearOrder I]
    (M₀ M₁ : ManyNodeVectorModel K) (R : I → M₁.E.points)
local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem receive_double (q : ℕ) [Fact q.Prime] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
    {Z : Type} [AddCommGroup Z] {N d : ℕ} [NeZero N] (_ : ¬ q ∣ N)
    (P Q : Z) (hQ : N • Q = P)
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N (M₀.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N (M₁.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → M₁.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints M₁.E.total (fieldPointArrow K F) (R i))
    [DecidableEq F] {J : I → Type}
    (W₀ W₁ : WeierstrassCurve.Affine K) (mark : ∀ i, J i → M₁.A.pointsOver F)
    (φ₀ : M₀.A.pointsOver F →+ Point (W₀.baseChange F)) (inj₀ : Function.Injective φ₀)
    (φ₁ : M₁.A.pointsOver F →+ Point (W₁.baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₀ : ∀ z x y h, φ₀ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₀.e ⁻¹ᵁ U K 2, pivotRatios M₀.e 2 z hy = ![x,y,1])
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ M₁.e ⁻¹ᵁ U K 2, pivotRatios M₁.e 2 z hy = ![x,y,1])
    (tor : ZMod N → Z → (Fin 2 → M₀.A.pointsOver F) → (Fin 2 → M₁.A.pointsOver F) → ∀ i, Labels J i → F)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    {L : Type} [NormedField L] [Algebra Base L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[Base] L))
    (_ : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
    (π : Idx → CurveBoxBlock I)
    (bad : ↥(receivingPlaces F place) → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
    let base := fun z i => M₁.E.project _ (p z i)
    let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx (manyNodeDoubleGood base mark)
    let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ (vector M₀ M₁ β₀ β₁ p) tor)
    (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).W i)‖ ≤ (q:ℝ)^12) →
    ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).B i)‖ ≤ Real.exp H := by
  let m := row (I:=I) M₀ M₁
  obtain ⟨H,hH,run⟩ := manyNodeVectorReceiveRows (fun i => (m i).E) (fun i => (m i).e)
    (fun i => (m i).he) (fun i => (m i).s) (fun i => (m i).hs) (fun i => (m i).k)
    (ground M₀ M₁ R) (fun i => (m i).c) (fun i => (m i).hc) (fun i => (m i).coeff)
    (fun i => (m i).model) q
  refine ⟨H,hH,?_⟩
  intro F _ _ _ Z _ N d _ cop P Q hQ basis β₀ β₁ idx p hR _ J W₀ W₁ mark φ₀ inj₀ φ₁ inj₁
    compat₀ compat₁ tor Base _ _ _ place _ _ L _ _ σ norm π bad base ok a
  exact run idx cop place σ norm ok a π bad
    (reads_double M₀ M₁ R P Q hQ basis β₀ β₁ idx p hR W₀ W₁ mark φ₀ inj₀ φ₁ inj₁ compat₀ compat₁ tor)
#print axioms receive_double
end ManyNodeVectorModel
end
end Q484.JointCrystal
