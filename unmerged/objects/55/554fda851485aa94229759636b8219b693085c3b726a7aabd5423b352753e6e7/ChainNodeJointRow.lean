import Q484.SingleCrystal.ChainNodePriceRow
namespace Q484.JointCrystal
open Q484.Height Q484.HeightFull Q484.Crystal Q484.Height.MarkedProjection
open Q484.Local Q484.AddChange WeierstrassCurve.Affine
open scoped Classical
set_option maxHeartbeats 2000000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false

theorem chainNodeJointRow {K F I A₀ A₁ Z : Type} [Field K] [Field F] [NumberField F] [Algebra K F]
    [LinearOrder I] [Fintype I] [AddCommGroup A₀] [AddCommGroup A₁] [AddCommGroup Z]
    {J : I → Type} [∀ i, Fintype (Labels J i)]
    {N d : ℕ} [NeZero N] [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (P Q : Z) (hQ : N • Q = P) (basis : killedBy N Z ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N) (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    (idx : Fin d ≃ Col I (PairIndex I))
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : I → Z →+ A₁) (basePt : Z → I → A₁)
    (hbase : ∀ z i, base i z = basePt z i)
    (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ →+ Point (W₀.baseChange F)) (φ₁ : A₁ →+ Point (W₁.baseChange F))
    (hn : ∀ i k, (2:ℕ) • φ₁ (mark i k) ≠ 0)
    {T : ∀ i, J i → Type} [∀ i k, AddCommGroup (T i k)]
    (pr : ∀ i k, T i k →+ A₁) (lift : ∀ i k, Z →+ T i k)
    (hl : ∀ i k z, pr i k (lift i k z) = base i z)
    (vec : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → Z → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)
    (Crow : ℝ)
    (price : (∀ i k, (2:ℕ) • mark i k ≠ 0) →
      (∀ i k z, pr i k (lift i k z) = basePt z i) →
      let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx (manyNodeDoubleGood basePt mark)
      let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
        (manyNodeDoublePhysical W₀ W₁ basePt mark φ₀ φ₁ vec tor)
      let pt := fun y => point (ok y) (a y)
      let coord := fun y (j : Unit × Q484.Height.MarkedProjection.P (Labels J)) =>
        pt y j.1 j.2 / pt y j.1 (denom (Labels J) j.1)
      ∀ y, jointEnvelope (fun w => ∃ i, coord y i = w) (Crow*(1+Real.log N))) :
    let ok := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (fun z i => base i z) mark)
    let a := manyNodeDoubleRows P Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical W₀ W₁ (fun z i => base i z) mark φ₀ φ₁ vec tor)
    ∀ y, jointEnvelope (fun w => ∃ i, ratio (point (ok y) (a y)) i = w) (Crow*(1+Real.log N)) := by
  have hn' (i : I) (k : J i) : (2:ℕ) • mark i k ≠ 0 := by
    intro hz
    apply hn i k
    rw [← map_nsmul,hz,map_zero]
  have he : basePt = (fun z i => base i z) := (funext fun z => funext (hbase z)).symm
  subst basePt
  exact price hn' hl

#print axioms chainNodeJointRow
end Q484.JointCrystal
