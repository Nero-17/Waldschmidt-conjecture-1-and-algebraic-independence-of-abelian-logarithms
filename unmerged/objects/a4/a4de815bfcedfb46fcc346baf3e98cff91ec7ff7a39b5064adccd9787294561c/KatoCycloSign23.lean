import Q484.SignedFull.KatoCycloAction23
import Q484.SignedFull.KatoCycloSignResult23
namespace Q484.Signed
variable (Wq : WeierstrassCurve.Affine ℚ) [Module.Finite ℤ Wq.Point]
local notation "Ω" => AlgebraicClosure ℚ
local notation "Γ₀" => (Ω ≃ₐ[ℚ] Ω)

set_option backward.isDefEq.respectTransparency true
set_option maxHeartbeats 3600000 in
theorem katoCycloSign23 (p : ℕ) [Fact p.Prime] {Δ M : Type}
    [Group Δ] [Fintype Δ] [TopologicalSpace Δ] [DiscreteTopology Δ]
    [AddCommGroup M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [DistribMulAction Γ₀ M] [ContinuousSMul Γ₀ M]
    (χ : Γ₀ →* Δ) (hχ : Continuous χ)
    (onto : ∀ n, Function.Surjective (χ.comp (cyclotomicLayer p n).subtype)) :
    let π := fun n => χ.comp (cyclotomicLayer p n).subtype
    ∃ (d₀ : ∀ n, katoHOne22 (cyclotomicLayer p (n+1)) M →+ katoHOne22 (cyclotomicLayer p n) M)
      (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
      (R : katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d₀ →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (cyclotomicLayer p n) M) d₀)
      (A : Δ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      katoCycloSignResult23 Wq p R C A := by
  classical
  intro π
  exact (katoCycloAction23 (M := M) p χ hχ onto).elim fun d hd =>
    hd.elim fun u hu => hu.elim fun _ hc => hc.elim fun C hC =>
      hC.elim fun R hR => hR.elim fun A h =>
        ⟨d,u,R,C,A,katoCycloSignResultOfTrace23 Wq p R C A h.2.2.2.1 h.2.2.2.2.1⟩

#print axioms katoCycloSign23
end Q484.Signed
