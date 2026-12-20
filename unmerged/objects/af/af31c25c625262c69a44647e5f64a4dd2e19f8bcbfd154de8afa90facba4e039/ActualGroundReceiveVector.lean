import Q484.SingleCrystal.ChainVectorReceiveDouble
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
    (V : ManyNodeVectorModel K) (R : I → V.E.points)
local notation "Idx" => I ⊕ (Bool × Fin 2)
theorem actualGroundReceiveVector (q : ℕ) [Fact q.Prime] :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {F : Type} [Field F] [NumberField F] [Algebra K F]
    {Z : Type} [AddCommGroup Z] {N d : ℕ} [NeZero N] (_ : ¬ q ∣ N)
    (P Q : Z) (hQ : N • Q = P)
    (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₁ : killedBy N (V.A.pointsOver F) ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I)) (p : Z →+ (I → V.E.ambientPoints F))
    (hR : ∀ i, p P i = restrictPoints V.E.total (fieldPointArrow K F) (R i))
    (base : I → Z →+ V.A.pointsOver F) (proj : ∀ z i, V.E.project _ (p z i) = base i z)
    [DecidableEq F] {J : I → Type}
    (W₁ : WeierstrassCurve.Affine K) (mark : ∀ i, J i → V.A.pointsOver F)
    (φ₁ : V.A.pointsOver F →+ Point (W₁.baseChange F)) (inj₁ : Function.Injective φ₁)
    (compat₁ : ∀ z x y h, φ₁ z = .some x y h →
      ∃ hy : z.toMul.left (⊥ : PrimeSpectrum F) ∈ V.e ⁻¹ᵁ U K 2, pivotRatios V.e 2 z hy = ![x,y,1])
    (tor : ZMod N → Z → (Fin 2 → V.A.pointsOver F) → (Fin 2 → V.A.pointsOver F) → ∀ i, Labels J i → F)
    {Base : Type} [Field Base] [NumberField Base] [Algebra Base F]
    (place : Ideal (𝓞 Base)) [place.IsMaximal] [place.LiesOver (Ideal.span {(q : ℤ)})]
    {L : Type} [NormedField L] [Algebra Base L]
    (σ : ↥(primesOverFinset place (𝓞 F)) → (F →ₐ[Base] L))
    (_ : ∀ v z, ‖σ v z‖ = ‖algebraMap F (receiveField F q place v) z‖)
    (π : Idx → CurveBoxBlock I)
    (bad : ↥(receivingPlaces F place) → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N)),
    let b := fun z i => base i z
    let ok := manyNodeDoubleRows P Q hQ basis β₁ β₁ idx (manyNodeDoubleGood b mark)
    let a := manyNodeDoubleRows P Q hQ basis β₁ β₁ idx
      (manyNodeDoublePhysical W₁ W₁ b mark φ₁ φ₁ (vector V V β₁ β₁ p) tor)
    (∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).W i)‖ ≤ (q:ℝ)^12) →
    ∀ v y, ok y → ∀ i, curveBoxPair idx (π i) y ∉ bad v (π i) (y (idx.symm .scalar)) →
      ‖σ ((receivingIndex F place).symm v) ((a y).B i)‖ ≤ Real.exp H := by
  obtain ⟨H,hH,run⟩ := receive_double V V R q
  refine ⟨H,hH,?_⟩
  intro F _ _ _ Z _ N d _ cop P Q hQ basis β idx p hR base proj _ J W mark φ inj
    compat tor Base _ _ _ place _ _ L _ _ σ norm π bad
  have eq : (fun z i => V.E.project _ (p z i)) = (fun z i => base i z) :=
    funext fun z => funext (proj z)
  have h := run cop P Q hQ basis β β idx p hR W W mark φ inj φ inj compat compat tor place σ norm π bad
  rw [← eq]
  exact h
#print axioms actualGroundReceiveVector
end ManyNodeVectorModel
end
end Q484.JointCrystal
