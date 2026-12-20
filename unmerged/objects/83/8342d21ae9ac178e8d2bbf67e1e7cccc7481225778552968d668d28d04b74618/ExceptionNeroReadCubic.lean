import Q484.Crystal.ExceptionNeroCubicSplit
import Q484.Crystal.ExceptionNeroDropLabels

namespace Q484.Crystal

/-- Fix the labels before the pure-power parameters or the diagonal point
are chosen. The remaining two exponents use exactly the unused slots. -/
theorem exceptionNeroReadCubic {K : Type} [Field K] (p q : Fin 4 → K × K)
    (r s : Fin 4 → Fin 5 → K)
    (hr : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (r d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 0)
    (hs : ∀ (d : Fin 4) (u : Fin 2 → K), fourPolarRead p q (s d) (fun _ => u) =
      u 0 ^ d.val * u 1 ^ (3-d.val) * u 1)
    {a b k e : ℕ} (h : a+b=3*k+e) :
    ∃ (d : Fin k → Fin 4) (i j : ℕ), i+j=e ∧
      ∀ (A B : K) (u : Fin 2 → K),
        (∏ l, (A * fourPolarRead p q (r (d l)) (fun _ => u) +
          B * fourPolarRead p q (s (d l)) (fun _ => u))) * u 0 ^ i * u 1 ^ j =
        (A*u 0+B*u 1)^k * u 0 ^ a * u 1 ^ b := by
  let x := min a (3*k)
  let y := 3*k-x
  have xy : x+y=3*k := by unfold y x; omega
  have hx : x ≤ a := min_le_left _ _
  have hy : y ≤ b := by unfold y x; omega
  obtain ⟨d,_,_,hd⟩ := exceptionNeroCubicSplit xy
  refine ⟨d,a-x,b-y,by omega,?_⟩
  intro A B u
  have step (l : Fin k) :
      A * fourPolarRead p q (r (d l)) (fun _ => u) +
      B * fourPolarRead p q (s (d l)) (fun _ => u) =
      (A*u 0+B*u 1) * (u 0^(d l).val * u 1^(3-(d l).val)) := by
    rw [hr,hs]
    ring
  simp only [step,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
    Fintype.card_fin,hd K (u 0) (u 1)]
  have hx' : u 0 ^ x * u 0 ^ (a-x) = u 0 ^ a := by rw [← pow_add,Nat.add_sub_of_le hx]
  have hy' : u 1 ^ y * u 1 ^ (b-y) = u 1 ^ b := by rw [← pow_add,Nat.add_sub_of_le hy]
  calc
    _ = (A*u 0+B*u 1)^k * (u 0 ^ x * u 0 ^ (a-x)) * (u 1 ^ y * u 1 ^ (b-y)) := by ring
    _ = _ := by rw [hx',hy']

#print axioms exceptionNeroReadCubic
end Q484.Crystal
