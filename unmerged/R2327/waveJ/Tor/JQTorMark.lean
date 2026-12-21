import JPTorSample
namespace Q484.Local
variable {V G : Type} [AddCommGroup V] [AddCommGroup G] {k draws n : ℕ}
    (F : Type*) [Field F] [CharZero F] (p : V →+ G) (onto : Function.Surjective p)
    [Module F p.ker] (N : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)
    (c : V) (hc : N • c = y) (e : Fin k ↪ Fin draws)
    (x : Fin draws → {z : V // N • z = y} × (Fin n → {t : V // N • t = 0})) (j : Fin k)
theorem fwMarkedSample_change_zero :
    ((fwMarkedSample (fwVectorRow F p onto n N hn y c hc) e 0 x).1 j).val -
      ((fwMarkedSample (fwVectorRow F p onto n N hn y b hb) e 0 x).1 j).val = p b - p c := by
  rw [fwMarkedSample_zero F p onto N hn y c hc e x j,
      fwMarkedSample_zero F p onto N hn y b hb e x j]
  abel
theorem fwMarkedSample_change_succ (i : Fin n) :
    (fwMarkedSample (fwVectorRow F p onto n N hn y c hc) e i.succ x).1 j =
      (fwMarkedSample (fwVectorRow F p onto n N hn y b hb) e i.succ x).1 j := by
  apply Subtype.ext
  exact (fwMarkedSample_succ F p onto N hn y c hc e x j i).trans
    (fwMarkedSample_succ F p onto N hn y b hb e x j i).symm
end Q484.Local
