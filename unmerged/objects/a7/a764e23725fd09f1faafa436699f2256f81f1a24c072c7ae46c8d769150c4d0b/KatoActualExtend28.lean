import Q484.SignedFull.KatoExtend27
import Q484.SignedFull.KatoLinear28

namespace Q484.Signed
open scoped TensorProduct
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)
set_option maxHeartbeats 4500000
set_option maxRecDepth 8192

def katoExtension28 (p : ℕ) [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    (R : D →+ U) (C : U →+ D) (A : (ZMod p)ˣ → U →+ U) : Prop :=
    ∀ [Module ℤ_[p] D] [Module ℤ_[p] U],
    (∀ x : D, (∀ n : ℕ, ∃ y : D, (p ^ n : ℕ) • y = x) → x = 0) →
    (∀ x : U, (∀ n : ℕ, ∃ y : U, (p ^ n : ℕ) • y = x) → x = 0) →
    ∃ (res : (ℚ_[p] ⊗[ℤ_[p]] D) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U))
      (cor : (ℚ_[p] ⊗[ℤ_[p]] U) →ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] D))
      (action : (ZMod p)ˣ →* ((ℚ_[p] ⊗[ℤ_[p]] U) ≃ₗ[ℚ_[p]] (ℚ_[p] ⊗[ℤ_[p]] U))),
      (∀ b, res ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] R b) ∧
      (∀ b, cor ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] C b) ∧
      (∀ x b, action x ((1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] b) = (1 : ℚ_[p]) ⊗ₜ[ℤ_[p]] A x b)

set_option backward.isDefEq.respectTransparency true
theorem katoAbstractExtend28 {p : ℕ} [Fact p.Prime] {D U : Type}
    [AddCommGroup D] [AddCommGroup U]
    (R : D →+ U) (C : U →+ D) (A : (ZMod p)ˣ → U →+ U)
    (one : ∀ b, A 1 b = b) (mul : ∀ x y b, A (x*y) b = A x (A y b)) :
    katoExtension28 p R C A := by
  unfold katoExtension28
  intro _ _ sepD sepU
  exact katoExtend27 (p := p) R C A one mul
    (fun a b => (katoLinear28 (p := p) R sepU).map_smul a b)
    (fun a b => (katoLinear28 (p := p) C sepD).map_smul a b)
    (fun x a b => (katoLinear28 (p := p) (A x) sepU).map_smul a b)

theorem katoActualExtend28 (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M] :
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧
      (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧ katoExtension28 p R C A := by
  classical
  intro π
  refine Exists.imp (fun d hd => ?_) (katoCycloActual27 (M := M) p)
  refine Exists.imp (fun u hu => ?_) hd
  exact hu.elim fun c h => by
    refine Exists.imp (fun C hC => ?_) h
    refine Exists.imp (fun R hR => ?_) hC
    refine Exists.imp (fun A hA => ?_) hR
    exact ⟨hA.2.2.2.1, hA.2.2.2.2.1,
      katoAbstractExtend28 (p := p) R C A hA.2.1 hA.2.2.1⟩

#print axioms katoActualExtend28
end Q484.Signed

