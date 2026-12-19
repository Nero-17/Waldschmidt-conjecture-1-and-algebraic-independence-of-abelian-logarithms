import Q484.SignedFull.KatoAdjacent23
import Q484.SignedFull.KatoTowerTrace23

namespace Q484.Signed

theorem katoTowerUnique23 {G : ℕ → Type*} [∀ n, Group (G n)]
    {Δ M : Type*} [Group Δ] [Fintype Δ] [AddCommGroup M]
    [∀ n, DistribMulAction (G n) M] [∀ n, TopologicalSpace (G n)]
    [TopologicalSpace M] [IsTopologicalAddGroup M]
    (π : ∀ n, G n →* Δ) (s t : ∀ n, Δ → G n)
    (hs : ∀ n x, π n (s n x) = x) (ht : ∀ n x, π n (t n x) = x)
    {down : ∀ n, katoHOne22 (G (n+1)) M →+ katoHOne22 (G n) M}
    {up : ∀ n, katoHOne22 (π (n+1)).ker M →+ katoHOne22 (π n).ker M}
    (r : katoCompatible22 down →+ katoCompatible22 up)
    (c : katoCompatible22 up →+ katoCompatible22 down)
    (a : Δ → katoCompatible22 up →+ katoCompatible22 up)
    (rn : ∀ n, katoHOne22 (G n) M →+ katoHOne22 (π n).ker M)
    (cn dn : ∀ n, katoHOne22 (π n).ker M →+ katoHOne22 (G n) M)
    (an : ∀ n, Δ → katoHOne22 (π n).ker M →+ katoHOne22 (π n).ker M)
    (hr : ∀ b n, (r b).val n = rn n (b.val n))
    (hc : ∀ b n, (c b).val n = cn n (b.val n))
    (ha : ∀ x b n, (a x b).val n = an n x (b.val n))
    (rep : ∀ n (b : katoHOne22 (π n).ker M) (f : (π n).ker → M),
      b.val = QuotientAddGroup.mk f →
      (cn n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) (s n) (hs n) f))
    (rep' : ∀ n (b : katoHOne22 (π n).ker M) (f : (π n).ker → M),
      b.val = QuotientAddGroup.mk f →
      (dn n b).val = QuotientAddGroup.mk (katoTransfer22 (π n) (t n) (ht n) f))
    (tr : ∀ n b, rn n (dn n b) = ∑ x : Δ, an n x b)
    (deg : ∀ n b, dn n (rn n b) = Fintype.card Δ • b) :
    (∀ b, r (c b) = ∑ x : Δ, a x b) ∧ (∀ b, c (r b) = Fintype.card Δ • b) := by
  have eq (n : ℕ) : cn n = dn n := katoCorUnique23 (π n) (s n) (t n)
    (hs n) (ht n) (cn n) (dn n) (rep n) (rep' n)
  exact katoTowerTrace23 r c a rn dn an hr (fun b n => by rw [hc, eq]) ha tr deg

#print axioms katoTowerUnique23
end Q484.Signed
