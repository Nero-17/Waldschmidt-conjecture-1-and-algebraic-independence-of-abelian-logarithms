import Q484.SignedFull.KatoCompatibleModule35
namespace Q484.Signed

theorem katoTowerLinear39 (p : ℕ) [Fact p.Prime] {G : ℕ → Type} {M : Type}
    [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [ContinuousConstSMul ℤ_[p] M]
    [∀ n, DistribMulAction (G n) M] [∀ n, SMulCommClass ℤ_[p] (G n) M]
    [∀ n, ContinuousSMul (G n) M]
    (hm : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0)
    (step : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M) :
    letI := katoHOneTowerModule35 p G M hm step
    ∀ {B : Type} [AddCommGroup B] [Module ℤ_[p] B]
      (f : B →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) step),
      ∃ F : B →ₗ[ℤ_[p]] katoCompatible22 (A := fun n => katoHOne22 (G n) M) step,
        ∀ b, F b = f b := by
  letI := katoHOneTowerModule35 p G M hm step
  intro B _ _ f
  exact ⟨katoLinear28 (p := p) f
    (katoCompatibleSeparated28 p (A := fun n => katoHOne22 (G n) M) step
      (fun n => katoHOneSeparated28 p (G n) hm)), fun _ => rfl⟩

theorem katoTowerProjection39 (p : ℕ) [Fact p.Prime] {G : ℕ → Type} {M : Type}
    [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [ContinuousConstSMul ℤ_[p] M]
    [∀ n, DistribMulAction (G n) M] [∀ n, SMulCommClass ℤ_[p] (G n) M]
    [∀ n, ContinuousSMul (G n) M]
    (hm : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0)
    (step : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M) (i : ℕ) :
    letI := katoHOneTowerModule35 p G M hm step
    letI := katoHOneModule35 p (G i) M
    ∃ pr : katoCompatible22 (A := fun n => katoHOne22 (G n) M) step →ₗ[ℤ_[p]] katoHOne22 (G i) M,
      ∀ x, pr x = x.val i := by
  letI := katoHOneTowerModule35 p G M hm step
  letI := katoHOneModule35 p (G i) M
  let ev : katoCompatible22 (A := fun n => katoHOne22 (G n) M) step →+ katoHOne22 (G i) M :=
    { toFun := fun x => x.val i
      map_zero' := rfl
      map_add' := fun _ _ => rfl }
  exact ⟨katoLinear28 (p := p) ev (katoHOneSeparated28 p (G i) hm), fun _ => rfl⟩

#print axioms katoTowerLinear39
#print axioms katoTowerProjection39
end Q484.Signed
