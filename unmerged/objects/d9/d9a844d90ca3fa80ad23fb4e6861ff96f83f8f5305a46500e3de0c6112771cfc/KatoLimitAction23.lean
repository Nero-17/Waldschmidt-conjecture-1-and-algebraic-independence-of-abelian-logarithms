import Q484.SignedFull.KatoStepAction23
import Q484.SignedFull.KatoTower22

namespace Q484.Signed

set_option maxHeartbeats 2600000 in
theorem katoLimitAction23 {G B : ℕ → Type*} {Δ M : Type*}
    [∀ n, Group (G n)] [∀ n, Group (B n)] [∀ n, Fintype (B n)] [Group Δ]
    [AddCommGroup M] [∀ n, DistribMulAction (G n) M]
    [∀ n, TopologicalSpace (G n)] [TopologicalSpace M] [IsTopologicalAddGroup M]
    [∀ n, ContinuousSMul (G n) M]
    (π : ∀ n, G n →* Δ) (ρ : ∀ n, G n →* B n)
    (e : ∀ n, (ρ n).ker ≃* G (n+1))
    (he : ∀ n (x : (ρ n).ker), π (n+1) (e n x) = π n x)
    (sm : ∀ n (x : (ρ n).ker) (m : M), e n x • m = (x : G n) • m)
    (s : ∀ n, Δ → G n) (hs : ∀ n x, π n (s n x) = x)
    (t : ∀ n, B n → (π n).ker) (ht : ∀ n y, ρ n (t n y) = y)
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (hd : ∀ n a (f : G (n+1) → M), a.val = QuotientAddGroup.mk f →
      (d n a).val = QuotientAddGroup.mk (katoTransfer22 (ρ n) (fun y => (t n y : G n))
        (ht n) (fun v => f (e n v))))
    (hu : ∀ n a (f : (π (n+1)).ker → M), a.val = QuotientAddGroup.mk f →
      (u n a).val = QuotientAddGroup.mk (katoTransfer22 ((ρ n).comp (π n).ker.subtype)
        (t n) (ht n) (fun v => f (katoUpper23 (π n) (ρ n) (π (n+1)) (e n) (he n) v))))
    (r : ∀ n, katoHOne22 (G n) M →+ katoHOne22 (π n).ker M)
    (a : ∀ n, Δ → katoHOne22 (π n).ker M →+ katoHOne22 (π n).ker M)
    (hr : ∀ n b (f : G n → M), b.val = QuotientAddGroup.mk f →
      (r n b).val = QuotientAddGroup.mk (fun v : (π n).ker => f v))
    (ha : ∀ n x b (f : (π n).ker → M), b.val = QuotientAddGroup.mk f →
      (a n x b).val = QuotientAddGroup.mk (katoConjCochain22 (π n) (s n x) f)) :
    ∃ (R : katoCompatible22 d →+ katoCompatible22 u)
      (A : Δ → katoCompatible22 u →+ katoCompatible22 u),
      (∀ b n, (R b).val n = r n (b.val n)) ∧
      (∀ x b n, (A x b).val n = a n x (b.val n)) ∧
      (∀ b, A 1 b = b) ∧ ∀ x y b, A (x*y) b = A x (A y b) := by
  have cr (b : katoCompatible22 d) (n : ℕ) :
      u n (r (n+1) (b.val (n+1))) = r n (b.val n) := by
    rw [← b.property n]
    exact (katoStepRes23 (π n) (ρ n) (π (n+1)) (e n) (he n) (t n) (ht n)
      (u n) (hu n) (d n) (hd n) (r n) (r (n+1)) (hr n) (hr (n+1)) _).symm
  have ca (x : Δ) (b : katoCompatible22 u) (n : ℕ) :
      u n (a (n+1) x (b.val (n+1))) = a n x (b.val n) := by
    rw [← b.property n]
    exact (katoStepAction23 (π n) (ρ n) (π (n+1)) (e n) (he n) (t n) (ht n)
      (u n) (hu n) (sm n) (s n) (s (n+1)) (hs n) (hs (n+1))
      (a n) (a (n+1)) (ha n) (ha (n+1)) x _).symm
  let R : katoCompatible22 d →+ katoCompatible22 u := by
    refine { toFun := ?_, map_zero' := ?_, map_add' := ?_ }
    · intro b
      exact ⟨fun n => r n (b.val n), cr b⟩
    · exact Subtype.ext (funext fun n => map_zero (r n))
    · intro b c
      exact Subtype.ext (funext fun n => map_add (r n) (b.val n) (c.val n))
  let A (x : Δ) : katoCompatible22 u →+ katoCompatible22 u := by
    refine { toFun := ?_, map_zero' := ?_, map_add' := ?_ }
    · intro b
      exact ⟨fun n => a n x (b.val n), ca x b⟩
    · exact Subtype.ext (funext fun n => map_zero (a n x))
    · intro b c
      exact Subtype.ext (funext fun n => map_add (a n x) (b.val n) (c.val n))
  refine ⟨R,A,fun _ _ => rfl,fun _ _ _ => rfl,?_,?_⟩
  · intro b
    exact Subtype.ext (funext fun n =>
      (katoHAction22 (π n) (s n) (hs n) (a n) (ha n)).1 (b.val n))
  · intro x y b
    exact Subtype.ext (funext fun n =>
      (katoHAction22 (π n) (s n) (hs n) (a n) (ha n)).2 x y (b.val n))

#print axioms katoLimitAction23
end Q484.Signed
