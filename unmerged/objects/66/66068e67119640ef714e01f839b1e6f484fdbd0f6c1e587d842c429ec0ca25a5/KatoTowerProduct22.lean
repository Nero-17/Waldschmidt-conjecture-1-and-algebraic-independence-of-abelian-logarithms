import Q484.SignedFull.KatoTower22
import Q484.SignedFull.KatoReps22
namespace Q484.Signed
theorem katoTowerProduct22 {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    {G Δ : ℕ → Type*} [∀ n, Group (G n)] [∀ n, Group (Δ n)] [∀ n, Fintype (Δ n)]
    {M : Type*} [AddCommGroup M] [∀ n, DistribMulAction (G n) M]
    [∀ n, TopologicalSpace (G n)] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (step : ∀ n, A (n+1) →+ A n)
    (down : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (cor : ∀ n, A n →+ katoHOne22 (G n) M)
    {B : ℕ → Type*} [∀ n, Group (B n)] [∀ n, Fintype (B n)]
    (π : ∀ n, G n →* Δ n) (ρ : ∀ n, G n →* B n)
    (s : ∀ n, Δ n → (ρ n).ker) (hs : ∀ n x, π n (s n x) = x)
    (t : ∀ n, B n → (π n).ker) (ht : ∀ n y, ρ n (t n y) = y)
    (reps : ∀ n (a : A (n+1)), ∃ f : ((π n).prod (ρ n)).ker → M,
       (∀ x y : ((π n).prod (ρ n)).ker, f (x*y) = f x + (x : G n) • f y) ∧
       (cor n (step n a)).val = QuotientAddGroup.mk
         (katoTransfer22 (π n) (fun x => (s n x : G n)) (hs n)
           (katoTransfer22 ((ρ n).comp (π n).ker.subtype) (t n) (ht n)
             (fun u => f (katoNested22 (π n) (ρ n) u)))) ∧
       (down n (cor (n+1) a)).val = QuotientAddGroup.mk
         (katoTransfer22 (ρ n) (fun y => (t n y : G n)) (ht n)
           (katoTransfer22 ((π n).comp (ρ n).ker.subtype) (s n) (hs n)
             (fun u => f (katoSwap22 (π n) (ρ n) (katoNested22 (ρ n) (π n) u)))))) :
    ∃ C : katoCompatible22 step →+ katoCompatible22 down,
      ∀ a n, (C a).val n = cor n (a.val n) := by
  choose a b ha hb h using
    fun n => katoReps22 (M := M) (π n) (ρ n) (s n) (hs n) (t n) (ht n)
  refine katoTower22 (Δ := fun n => Δ n × B n) step down cor
    (fun n => (π n).prod (ρ n)) a b ha hb ?_
  intro n x
  obtain ⟨f, hf, e₁, e₂⟩ := reps n x
  refine ⟨f, hf, ?_, ?_⟩
  · rw [e₁, (h n f).1]
  · rw [e₂, (h n f).2]

#print axioms katoTowerProduct22
end Q484.Signed
