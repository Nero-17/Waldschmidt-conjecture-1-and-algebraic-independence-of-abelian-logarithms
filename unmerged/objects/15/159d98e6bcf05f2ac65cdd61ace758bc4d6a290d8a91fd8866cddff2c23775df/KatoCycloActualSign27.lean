import Q484.SignedFull.KatoCycloSignResult23
import Q484.SignedFull.KatoCycloActual27
namespace Q484.Signed
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option maxHeartbeats 6500000 in
theorem katoCycloActualSign27 (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point] (p : ℕ) [Fact p.Prime] {M : Type}
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M]
    :
    let π := fun n => (katoTameActual27 p).comp (cyclotomicLayer p n).subtype
    ∃ (d : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (cyclotomicLayer p n) M)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (A : (ZMod p)ˣ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
        katoCycloSignResult23 Wq p R C A ∧
        (∀ b n, (C b).val n = c n (b.val n)) ∧
        (∀ b, A 1 b = b) ∧ (∀ x y b, A (x*y) b = A x (A y b)) ∧
        (∀ b, R (C b) = ∑ x : (ZMod p)ˣ, A x b) ∧ (∀ b, C (R b) = Fintype.card (ZMod p)ˣ • b) ∧
        ∀ n, ∃ (s : (ZMod p)ˣ → cyclotomicLayer p n) (hs : ∀ x, π n (s x) = x),
          (∀ b (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
            (c n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) s hs f)) ∧
          (∀ (b : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d) (f : cyclotomicLayer p n → M), (b.val n).val = QuotientAddGroup.mk f →
            ((R b).val n).val = QuotientAddGroup.mk (fun v : (π n).ker => f v)) ∧
          (∀ x (b : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u) (f : (π n).ker → M), (b.val n).val = QuotientAddGroup.mk f →
            ((A x b).val n).val = QuotientAddGroup.mk (katoConjCochain22 (π n) (s x) f)) := by
  intro π
  refine Exists.imp (fun d hd => ?_) (katoCycloActual27 (M := M) p)
  refine Exists.imp (fun u hu => ?_) hd
  refine Exists.imp (fun c hc => ?_) hu
  refine Exists.imp (fun C hC => ?_) hc
  refine Exists.imp (fun R hR => ?_) hC
  refine Exists.imp (fun A h => ?_) hR
  exact ⟨katoCycloSignResultOfTrace23 Wq p R C A h.2.2.2.1 h.2.2.2.2.1, h⟩

#print axioms katoCycloActualSign27
end Q484.Signed
