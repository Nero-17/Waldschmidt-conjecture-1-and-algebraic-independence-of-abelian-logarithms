import JPTorRow
import JPShiftMarked

namespace Q484.Local
open Finset
open scoped Classical

/- Manuscript line 920. Both estimates use the same division point b
and fwVectorRow. Geometry must bound B separately for each test. -/
set_option maxHeartbeats 600000 in
theorem fw_row_factor_heavy {V G : Type} [AddCommGroup V] [AddCommGroup G]
    (F : Type*) [Field F] [CharZero F] (p : V →+ G) (onto : Function.Surjective p)
    [Module F p.ker] (n N : ℕ) (hn : 0 < N) (y b : V) (hb : N • b = y)
    [Fintype {z : V // N • z = y}] [Fintype {t : V // N • t = 0}]
    [Fintype {t : G // N • t = 0}]
    (L c : ℕ) (B : Finset {t : G // N • t = 0}) :
    let Row := {z : V // N • z = y} × (Fin n → {t : V // N • t = 0})
    let bound := fun (f : Row → G) =>
      (univ.filter (fun x : Fin L → Row =>
        c ≤ (univ.filter (fun j => ∃ t ∈ B, t.val = f (x j))).card)).card *
          Fintype.card {t : G // N • t = 0} ^ c ≤
        L.choose c * B.card ^ c * Fintype.card (Fin L → Row)
    bound (fun x => p x.1.val - p b) ∧ ∀ i : Fin n, bound (fun x => p (x.2 i).val) := by
  intro Row bound
  let v := fwVectorRow F p onto n N hn y b hb
  have aux (i : Fin (n + 1)) (f : Row → G) (hf : ∀ x, (v x i).val = f x) :
      bound f := by
    have he (x : Row) : (∃ t ∈ B, t.val = f x) ↔ v x i ∈ B := by
      constructor
      · rintro ⟨t, ht, h⟩
        exact (show t = v x i from Subtype.ext (h.trans (hf x).symm)) ▸ ht
      · exact fun h => ⟨v x i, h, hf x⟩
    unfold bound
    simp only [he]
    exact Q484.Main.shift_marked_heavy v i L c B
  constructor
  · exact aux 0 (fun x => p x.1.val - p b)
      (fun x => fwVectorRow_zero F p onto n N hn y b hb x)
  · intro i
    exact aux i.succ (fun x => p (x.2 i).val)
      (fun x => fwVectorRow_succ F p onto n N hn y b hb x i)

end Q484.Local
#print axioms Q484.Local.fw_row_factor_heavy
