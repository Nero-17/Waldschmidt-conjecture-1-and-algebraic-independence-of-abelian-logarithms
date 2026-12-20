import Q484.SignedFull.KatoTower22
import Q484.SignedFull.KatoTraceRational23

namespace Q484.Signed

theorem katoTowerTrace23 {A B : ℕ → Type*} [∀ n, AddCommGroup (A n)]
    [∀ n, AddCommGroup (B n)] {Δ : Type*} [Fintype Δ]
    {down : ∀ n, A (n+1) →+ A n} {up : ∀ n, B (n+1) →+ B n}
    (r : katoCompatible22 down →+ katoCompatible22 up)
    (c : katoCompatible22 up →+ katoCompatible22 down)
    (a : Δ → katoCompatible22 up →+ katoCompatible22 up)
    (rn : ∀ n, A n →+ B n) (cn : ∀ n, B n →+ A n) (an : ∀ n, Δ → B n →+ B n)
    (hr : ∀ b n, (r b).val n = rn n (b.val n))
    (hc : ∀ b n, (c b).val n = cn n (b.val n))
    (ha : ∀ x b n, (a x b).val n = an n x (b.val n))
    (tr : ∀ n b, rn n (cn n b) = ∑ x : Δ, an n x b)
    (deg : ∀ n b, cn n (rn n b) = Fintype.card Δ • b) :
    (∀ b, r (c b) = ∑ x : Δ, a x b) ∧ (∀ b, c (r b) = Fintype.card Δ • b) := by
  constructor
  · intro b
    apply Subtype.ext
    funext n
    change (r (c b)).val n = ((katoCompatible22 up).subtype (∑ x : Δ, a x b)) n
    rw [hr, hc, tr, map_sum, Finset.sum_apply]
    exact Finset.sum_congr rfl (fun x _ => (ha x b n).symm)
  · intro b
    apply Subtype.ext
    funext n
    change (c (r b)).val n = ((katoCompatible22 down).subtype (Fintype.card Δ • b)) n
    rw [hc, hr, deg, map_nsmul]
    rfl

#print axioms katoTowerTrace23
end Q484.Signed
