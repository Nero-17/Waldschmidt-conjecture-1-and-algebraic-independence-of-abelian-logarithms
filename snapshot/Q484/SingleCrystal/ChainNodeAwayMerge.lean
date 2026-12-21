import Q484.JointCrystal.ManyNodeDoubleShiftGeometry
import Q484.SingleCrystal.ChainNodeBounds
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection Q484.MovingCompare Q484.Local Q484.Crystal Q484.Upper
open WeierstrassCurve.Affine
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 10000
set_option backward.isDefEq.respectTransparency false
noncomputable section
variable {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
local notation "NoLabels" => (fun _ : Fin 2 => Empty)

open Q484.Local Q484.AddChange NumberField Finset
open scoped NumberField
theorem chainNodeAwayMerge {I E A₀ A₁ F K : Type} {J : I → Type} [LinearOrder I] [Fintype I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [NumberField F] [Algebra K F] [DecidableEq F] {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β₁ : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
(W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i, J i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, Labels J i → F)

    (recv : Finset (FinitePlace F)) (awayCount : ℕ) (Caway : ℝ) :
    let separated := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
        (manyNodeDoubleSeparated (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor)
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoubleGood (N:=N) (A₀:=A₀) base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β₁ idx
      (manyNodeDoublePhysical (K:=K) (F:=F) (N:=N) (J:=J) W₀ W₁ base mark φ₀ φ₁ vec tor)
    (∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ i, (bad v i r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i,
          v (separated y i) ≤ Real.exp (b v)) →
    ∃ b : FinitePlace F → ℝ, (∀ v, 0 ≤ b v) ∧
      (∀ st, coefficientCost st b (fun _ => 0) ≤ Caway*(1+Real.log N)) ∧
      ∃ bad : FinitePlace F → CurveBoxBlock I → ZMod N → Finset (Fin 2 → ZMod N),
        (∀ v r, ∑ i, (bad v i r).card ≤ awayCount) ∧
        ∀ v ∉ recv, ∀ y, curveBoxChartKeep idx (bad v) y → ∀ i,
          v (MarkedProjection.ratio (MarkedProjection.point (keep y) (values y)) i) ≤ Real.exp (b v) := by
  intro separated keep values h
  obtain ⟨b,hb,cost,bad,cut,outside⟩ := h
  refine ⟨b,hb,cost,bad,cut,?_⟩
  intro v hv y hy j
  have sub : ∃ i, separated y i = MarkedProjection.ratio (MarkedProjection.point (keep y) (values y)) j := by
    unfold separated keep values manyNodeDoubleRows manyNodeDoubleSeparated manyNodeDoublePhysical
    apply doubleGridJoin_ratio
    unfold manyNodeDoubleGood
    exact ⟨fun ⟨g,a,b⟩ => ⟨⟨g,b⟩,a⟩,fun ⟨⟨g,b⟩,a⟩ => ⟨g,a,b⟩⟩
  obtain ⟨i,hi⟩ := sub
  rw [← hi]
  exact outside v hv y hy i
#print axioms chainNodeAwayMerge
end
end Q484.JointCrystal
