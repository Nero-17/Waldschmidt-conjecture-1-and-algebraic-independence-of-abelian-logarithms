import Mathlib
namespace Q484.Crystal

/- Planning 20:37:03–20:42:06 UTC. Scalar arithmetic supplies the witnesses
for FourEulerAllowed pointwise. Keep this independent of polynomial proofs.
Separate parity and maximum-order arithmetic to limit omega case splits. -/
theorem exceptionNeroPairBudget {t M m l h j : ℕ}
    (hm : m ≤ M) (he : l + 2*h = t+m) (hj : j ≤ min t h)
    (hp : 2*h-j ≤ m) :
    t + (l+j-t) = l+j ∧ j+(l+j-t) ≤ M ∧ j ≤ min t ((t+M-l)/2) := by
  omega

theorem exceptionNeroBudget {n d t M m l h j : ℕ}
    (hn : 4 ∣ n) (hb : 4*d ≤ n) (ht : t ≤ d) (hM : M = n-d)
    (hm : m ≤ M) (he : l + 2*h = t+m) (hj : j ≤ min t h)
    (hp : 2*h-j ≤ m) (et : Even t) (em : Even m) :
    let J := min t ((t+M-l)/2)
    j ≤ J ∧ J ≤ t ∧ l ≤ n ∧ Even l ∧ Even (n-l) ∧
    4*(t-J) ≤ l ∧ Even (l-4*(t-J)) ∧
    3*(t-J)+(l-4*(t-J)) = l+J-t ∧
    3*(t-J)+J+(l-4*(t-J)) ≤ M := by
  let J := min t ((t+M-l)/2)
  have hjm : j ≤ J := (exceptionNeroPairBudget hm he hj hp).2.2
  have htJ : J ≤ t := min_le_left _ _
  have hlim : l + 2*J ≤ t+M := by unfold J; omega
  have hl : l ≤ n := by omega
  have el : Even l := by
    rw [Nat.even_iff] at et em ⊢
    omega
  have near : 4*(t-J) ≤ l+1 := by unfold J; omega
  have hslots : 4*(t-J) ≤ l := by
    rw [Nat.even_iff] at el
    omega
  refine ⟨hjm,htJ,hl,el,?_,hslots,?_,?_,?_⟩
  · rw [Nat.even_iff] at el ⊢
    omega
  · rw [Nat.even_iff] at el ⊢
    omega
  · omega
  · omega

theorem exceptionNeroBudgetRaise {t M l j : ℕ}
    (h : t ≤ l+j) (hle : j < min t ((t+M-l)/2)) :
    l+(j+1)-t = (l+j-t)+1 ∧ j+1+(l+(j+1)-t) ≤ M ∧ j+1 ≤ t := by
  omega

theorem exceptionNeroBudgetLeak {t M l J h : ℕ}
    (hb : l+2*J ≤ t+M) (hh : 2*h ≤ l) :
    l-2*h + 2*min t (J+h) ≤ t+M := by
  omega

#print axioms exceptionNeroPairBudget
#print axioms exceptionNeroBudget
#print axioms exceptionNeroBudgetRaise
#print axioms exceptionNeroBudgetLeak
end Q484.Crystal
