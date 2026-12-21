import Q484.SignedFull.KatoHOneModule35
import Q484.SignedFull.KatoLinear28
import Q484.SignedFull.KatoSeparated28
namespace Q484.Signed
variable (p : ℕ) [Fact p.Prime] {A : ℕ → Type} [∀ n, AddCommGroup (A n)]
    [∀ n, Module ℤ_[p] (A n)] (d : ∀ n, A (n+1) →+ A n)
    (sep : ∀ i (x : A i), (∀ n : ℕ, ∃ y : A i, (p ^ n : ℕ) • y = x) → x = 0)

def katoCompatibleSubmodule35
    (hs : ∀ i (x : A i), (∀ n : ℕ, ∃ y : A i, (p ^ n : ℕ) • y = x) → x = 0) :
    Submodule ℤ_[p] (∀ n, A n) where
  carrier := katoCompatible22 (A := A) d
  zero_mem' := (katoCompatible22 (A := A) d).zero_mem
  add_mem' := fun ha hb => (katoCompatible22 (A := A) d).add_mem ha hb
  smul_mem' := by
    intro a x hx n
    change d n (a • x (n+1)) = a • x n
    exact ((katoLinear28 (p := p) (d n) (hs n)).map_smul a (x (n+1))).trans
      (congrArg (fun y : A n => a • y) (hx n))

noncomputable def katoCompatibleModule35
    (hs : ∀ i (x : A i), (∀ n : ℕ, ∃ y : A i, (p ^ n : ℕ) • y = x) → x = 0) :
    Module ℤ_[p] (katoCompatible22 (A := A) d) :=
  inferInstanceAs (Module ℤ_[p] (katoCompatibleSubmodule35 p (A := A) d hs))

noncomputable def katoHOneTowerModule35 (G : ℕ → Type) (M : Type)
    [∀ n, Group (G n)] [∀ n, TopologicalSpace (G n)]
    [AddCommGroup M] [Module ℤ_[p] M] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [CompactSpace M] [T2Space M] [ContinuousConstSMul ℤ_[p] M]
    [∀ n, DistribMulAction (G n) M] [∀ n, SMulCommClass ℤ_[p] (G n) M]
    [∀ n, ContinuousSMul (G n) M]
    (hm : ∀ x : M, (∀ n : ℕ, ∃ y : M, (p ^ n : ℕ) • y = x) → x = 0)
    (step : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M) :
    Module ℤ_[p] (katoCompatible22 (A := fun n => katoHOne22 (G n) M) step) := by
  letI : ∀ n, Module ℤ_[p] (katoHOne22 (G n) M) := fun n => katoHOneModule35 p (G n) M
  exact katoCompatibleModule35 p (A := fun n => katoHOne22 (G n) M) step
    (fun n => katoHOneSeparated28 p (G n) hm)

#print axioms katoHOneTowerModule35
end Q484.Signed
