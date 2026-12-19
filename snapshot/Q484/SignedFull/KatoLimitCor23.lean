import Q484.SignedFull.KatoStepCor23
namespace Q484.Signed

set_option maxHeartbeats 2000000 in
theorem katoLimitCor23 {G B : ℕ → Type*} {Δ M : Type*} [∀ n, Group (G n)]
    [∀ n, Group (B n)] [∀ n, Fintype (B n)] [Group Δ] [Fintype Δ]
    [TopologicalSpace Δ] [DiscreteTopology Δ] [AddCommGroup M]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    [∀ n, DistribMulAction (G n) M] [∀ n, TopologicalSpace (G n)]
    [∀ n, IsTopologicalGroup (G n)] [∀ n, ContinuousSMul (G n) M]
    (π : ∀ n, G n →* Δ) (ρ : ∀ n, G n →* B n) (hπ : ∀ n, Continuous (π n))
    (e : ∀ n, (ρ n).ker ≃* G (n+1))
    (he : ∀ n (x : (ρ n).ker), π (n+1) (e n x) = π n x)
    (act : ∀ n x (m : M), e n x • m = (x : G n) • m)
    (s : ∀ n, Δ → (ρ n).ker) (hs : ∀ n x, π n (s n x) = x)
    (t : ∀ n, B n → (π n).ker) (ht : ∀ n y, ρ n (t n y) = y)
    (c : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (G n) M)
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (hc : ∀ n a (f : (π n).ker → M), a.val = QuotientAddGroup.mk f →
      (c n a).val = QuotientAddGroup.mk (katoTransfer22 (π n) (fun x => (s n x : G n)) (hs n) f))
    (hd : ∀ n a (f : G (n+1) → M), a.val = QuotientAddGroup.mk f →
      (d n a).val = QuotientAddGroup.mk
        (katoTransfer22 (ρ n) (fun y => (t n y : G n)) (ht n) (fun x => f (e n x))))
    (hu : ∀ n a (f : (π (n+1)).ker → M), a.val = QuotientAddGroup.mk f →
      (u n a).val = QuotientAddGroup.mk (katoTransfer22 ((ρ n).comp (π n).ker.subtype) (t n) (ht n)
        (fun x => f (katoUpper23 (π n) (ρ n) (π (n+1)) (e n) (he n) x)))) :
    ∃ C : katoCompatible22 u →+ katoCompatible22 d, ∀ a n, (C a).val n = c n (a.val n) := by
  have compat (a : katoCompatible22 u) (n : ℕ) :
      d n (c (n+1) (a.val (n+1))) = c n (a.val n) := by
    have sec (x : Δ) : π (n+1) (e n (s n x)) = x := (he n _).trans (hs n x)
    obtain ⟨_,C,_,_,hC,_⟩ := katoHTraceStrong23 (M := M) (π (n+1))
      (fun x => e n (s n x)) sec (hπ (n+1))
    have same := katoCorUnique23 (π (n+1)) (fun x => (s (n+1) x : G (n+1)))
      (fun x => e n (s n x)) (hs (n+1)) sec (c (n+1)) C (hc (n+1)) hC
    rw [same]
    exact (katoStepCor23 (π n) (ρ n) (π (n+1)) (e n) (he n) (act n)
      (s n) (hs n) (t n) (ht n) (c n) C (d n) (u n) (hc n) hC (hd n) (hu n)
      (a.val (n+1))).trans (congrArg (c n) (a.property n))
  refine ⟨{ toFun := fun a => ⟨fun n => c n (a.val n), compat a⟩
            map_zero' := ?_
            map_add' := ?_ }, fun _ _ => rfl⟩
  · exact Subtype.ext (funext fun n => map_zero (c n))
  · intro a b
    exact Subtype.ext (funext fun n => map_add (c n) (a.val n) (b.val n))

#print axioms katoLimitCor23
end Q484.Signed
