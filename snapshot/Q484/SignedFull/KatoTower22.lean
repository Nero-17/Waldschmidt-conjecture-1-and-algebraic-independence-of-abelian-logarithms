import Q484.SignedFull.KatoSection22

namespace Q484.Signed

def katoCompatible22 {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    (step : ∀ n, A (n+1) →+ A n) : AddSubgroup (∀ n, A n) where
  carrier := {a | ∀ n, step n (a (n+1)) = a n}
  zero_mem' := fun n => map_zero (step n)
  add_mem' := by
    intro a b ha hb n
    exact (map_add (step n) _ _).trans (congrArg₂ (· + ·) (ha n) (hb n))
  neg_mem' := by
    intro a ha n
    exact (map_neg (step n) _).trans (congrArg Neg.neg (ha n))

theorem katoTower22 {A : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    {G Δ : ℕ → Type*} [∀ n, Group (G n)] [∀ n, Group (Δ n)] [∀ n, Fintype (Δ n)]
    {M : Type*} [AddCommGroup M] [∀ n, DistribMulAction (G n) M]
    [∀ n, TopologicalSpace (G n)] [TopologicalSpace M] [IsTopologicalAddGroup M]
    (step : ∀ n, A (n+1) →+ A n)
    (down : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (cor : ∀ n, A n →+ katoHOne22 (G n) M)
    (π : ∀ n, G n →* Δ n) (s t : ∀ n, Δ n → G n)
    (hs : ∀ n x, π n (s n x) = x) (ht : ∀ n x, π n (t n x) = x)
    (reps : ∀ n (a : A (n+1)), ∃ f : (π n).ker → M,
       (∀ x y : (π n).ker, f (x*y) = f x + (x : G n) • f y) ∧
       (cor n (step n a)).val = QuotientAddGroup.mk (katoTransfer22 (π n) (s n) (hs n) f) ∧
       (down n (cor (n+1) a)).val = QuotientAddGroup.mk (katoTransfer22 (π n) (t n) (ht n) f)) :
    ∃ C : katoCompatible22 step →+ katoCompatible22 down,
      ∀ a n, (C a).val n = cor n (a.val n) := by
  have compat (a : katoCompatible22 step) (n : ℕ) :
      down n (cor (n+1) (a.val (n+1))) = cor n (a.val n) := by
    obtain ⟨f,hf,h₁,h₂⟩ := reps n (a.val (n+1))
    rw [a.property n] at h₁
    apply Subtype.ext
    rw [h₂,h₁]
    exact QuotientAddGroup.eq_iff_sub_mem.mpr
      (katoSection22 (π n) (s n) (t n) (hs n) (ht n) f hf)
  refine ⟨{ toFun := fun a => ⟨fun n => cor n (a.val n), compat a⟩
            map_zero' := ?_
            map_add' := ?_ }, fun _ _ => rfl⟩
  · exact Subtype.ext (funext fun n => map_zero (cor n))
  · intro a b
    exact Subtype.ext (funext fun n => map_add (cor n) (a.val n) (b.val n))

#print axioms katoTower22
end Q484.Signed
