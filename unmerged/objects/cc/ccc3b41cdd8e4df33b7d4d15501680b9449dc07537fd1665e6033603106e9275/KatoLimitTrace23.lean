import Q484.SignedFull.KatoLimitAction23
import Q484.SignedFull.KatoLimitCor23
import Q484.SignedFull.KatoTowerTrace23
namespace Q484.Signed

set_option maxHeartbeats 6000000 in
theorem katoLimitTrace23 {G B : ℕ → Type*} {Δ M : Type*} [∀ n, Group (G n)]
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
    (d : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M)
    (u : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M)
    (hd : ∀ n a (f : G (n+1) → M), a.val = QuotientAddGroup.mk f →
      (d n a).val = QuotientAddGroup.mk
        (katoTransfer22 (ρ n) (fun y => (t n y : G n)) (ht n) (fun x => f (e n x))))
    (hu : ∀ n a (f : (π (n+1)).ker → M), a.val = QuotientAddGroup.mk f →
      (u n a).val = QuotientAddGroup.mk (katoTransfer22 ((ρ n).comp (π n).ker.subtype) (t n) (ht n)
        (fun x => f (katoUpper23 (π n) (ρ n) (π (n+1)) (e n) (he n) x)))) :
    ∃ (R : katoCompatible22 (A := fun n => katoHOne22 (G n) M) d →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u)
      (C : katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (G n) M) d)
      (A : Δ → katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u →+ katoCompatible22 (A := fun n => katoHOne22 (π n).ker M) u),
      (∀ b, R (C b) = ∑ x : Δ, A x b) ∧ (∀ b, C (R b) = Fintype.card Δ • b) := by
  classical
  choose r c a hr hc ha tr deg using fun n => katoHTraceStrong23 (M := M)
    (π n) (fun x => (s n x : G n)) (hs n) (hπ n)
  obtain ⟨R,A,hR,hA,one,mul⟩ := katoLimitAction23 π ρ e he act
    (fun n x => (s n x : G n)) hs t ht d u hd hu r a hr ha
  obtain ⟨C,hC⟩ := katoLimitCor23 π ρ hπ e he act s hs t ht c d u hc hd hu
  have h := katoTowerTrace23 R C A r c a hR hC hA tr deg
  exact ⟨R,C,A,h.1,h.2⟩

#print axioms katoLimitTrace23
end Q484.Signed



