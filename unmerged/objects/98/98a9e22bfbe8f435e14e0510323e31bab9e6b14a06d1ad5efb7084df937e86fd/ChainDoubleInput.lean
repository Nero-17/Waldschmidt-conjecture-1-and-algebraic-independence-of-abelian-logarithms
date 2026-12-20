import Q484.SingleCrystal.ChainDoubleActual
import Q484.SingleCrystal.ChainWindowChart
namespace Q484.JointCrystal
open Q484.Height Q484.Height.MarkedProjection WeierstrassCurve.Affine Q484.HeightGrid Q484.Height.SigmaPeriods
open Q484.Mixed Q484.Height.ComplexFactor Q484.FourierCut Q484.Crystal Q484.Upper
open scoped Classical
noncomputable section
set_option maxHeartbeats 4600000
set_option maxRecDepth 12000
set_option backward.isDefEq.respectTransparency false
attribute [local instance] mode(Labels (upperMarks (I := I)))elsFintype
def ChainDoubleInput {I E A₀ A₁ F K : Type} [LinearOrder I] [AddCommGroup E] [AddCommGroup A₀] [AddCommGroup A₁]
    [Field K] [Field F] [Algebra K F] [DecidableEq F]  {N : ℕ} [NeZero N]
    (P₀ Q : E) (hQ : N • Q = P₀)
    (basis : killedBy N E ≃+ TorsionCoords I N)
    (β₀ : killedBy N A₀ ≃+ ZMod N × ZMod N)
    (β : killedBy N A₁ ≃+ ZMod N × ZMod N)
    {d : ℕ} [Fintype (Col I (PairIndex I))] [DecidableEq (Col I (PairIndex I))]
    (idx : Fin d ≃ Col I (PairIndex I))
    [Fintype I] [DistribMulAction (F ≃ₐ[K] F) E] [DistribMulAction (F ≃ₐ[K] F) A₀]
    [DistribMulAction (F ≃ₐ[K] F) A₁] [NumberField K] [NumberField F]
    (Ω₀ Ω : Matrix (Fin 2) (Fin 2) ℂ) (b : I → Fin 2 → ℂ) (γ : PairIndex I → ℂ)
    (charts : (I ⊕ (Bool × Fin 2)) → EllipticChart (Labels (upperMarks (I := I)))) (periods : (I ⊕ (Bool × Fin 2)) → FW.Periods)
    (imag : K) (g₂ : (I ⊕ (Bool × Fin 2)) → K) (Y : ∀ i, (Labels (upperMarks (I := I))) i → K)
    (W₀ W₁ : WeierstrassCurve.Affine K)
    (base : E → I → A₁) (mark : ∀ i : I, upperMarks i → A₁)
    (φ₀ : A₀ → Point (W₀.baseChange F)) (φ₁ : A₁ → Point (W₁.baseChange F))
    (vec : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → (I ⊕ (Bool × Fin 2)) → F)
    (tor : ZMod N → E → (Fin 2 → A₀) → (Fin 2 → A₁) → ∀ i, (Labels (upperMarks (I := I))) i → F)
    (τ₀ : F →ₐ[ℚ] ℂ) : Prop :=
    (∀ (g : F ≃ₐ[K] F) z i, g • base z i = base (g • z) i) ∧
    (∀ (g : F ≃ₐ[K] F) i j, g • mark i j = mark i j) ∧
    (∀ (g : F ≃ₐ[K] F) (y : A₀), φ₀ (g • y) = Point.map (W' := W₀) g.toAlgHom (φ₀ y)) ∧
    (∀ (g : F ≃ₐ[K] F) (y : A₁), φ₁ (g • y) = Point.map (W' := W₁) g.toAlgHom (φ₁ y)) ∧
    (∀ (g : F ≃ₐ[K] F) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i, g (vec r z a b i) = vec r (g • z) (fun j => g • a j) (fun j => g • b j) i) ∧
    (∀ (g : F ≃ₐ[K] F) (r : ZMod N) (z : E) (a : Fin 2 → A₀) (b : Fin 2 → A₁), manyNodeDoubleGood base mark r z a b →
      ∀ i j, g (tor r z a b i j) = tor r (g • z) (fun j => g • a j) (fun j => g • b j) i j) ∧
    let Z := periodForms ((modeColumns I).trans idx.symm)
      (manyNodeSplitPeriods idx.symm Ω₀ Ω b γ) (columnFlip ∘ idx)
    let keep := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx (manyNodeDoubleGood base mark)
    let values := manyNodeDoubleRows P₀ Q hQ basis β₀ β idx
      (manyNodeDoublePhysical W₀ W₁ base mark φ₀ φ₁ vec tor)
    τ₀ (algebraMap K F imag) = Complex.I ∧
    (∀ i, τ₀ (algebraMap K F (g₂ i)) = (charts i).g₂) ∧
    (∀ i j, τ₀ (algebraMap K F (Y i j)) = (charts i).Y ((charts i).q i j)) ∧
    (∀ y, keep y → GridManyValues τ₀.toRingHom (values y) Z charts
      (fun j => (Q484.FourierCut.gridPoint (torsionEquiv d N y) j : ℂ))) ∧
    (∀ y : Multiplicative (Fin d → ZMod N), (∀ j, ∀ u ∈ hpPoleMarks (charts j) j, ∀ t,
      Z.z j (hpComplexCenter y) - u ≠ FW.period (periods j) t) → keep y.toAdd) 
#print axioms ChainDoubleInput
end
end Q484.JointCrystal
