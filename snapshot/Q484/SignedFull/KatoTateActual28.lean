import Q484.Height.VectorTorsion
import Q484.SignedFull.KatoTateSeparated28

namespace Q484.Signed
open Q484.Height

def katoTateActual28 (p : ℕ) (E : Type*) [AddCommGroup E] :
    AddSubgroup (∀ n : ℕ, killedBy (p ^ n) E) where
  carrier := {t | ∀ n, p • (t (n+1)).val = (t n).val}
  zero_mem' := fun _ => smul_zero p
  add_mem' := by
    intro a b ha hb n
    change p • ((a (n+1)).val + (b (n+1)).val) = (a n).val + (b n).val
    rw [smul_add, ha n, hb n]
  neg_mem' := by
    intro a ha n
    change p • (-(a (n+1)).val) = -(a n).val
    rw [smul_neg, ha n]

variable (p : ℕ) (E : Type*) [AddCommGroup E]

def katoTateProj28 (n : ℕ) : katoTateActual28 p E →+ E where
  toFun t := (t.val n).val
  map_zero' := rfl
  map_add' _ _ := rfl

theorem katoTateDetect28 (t : katoTateActual28 p E)
    (h : ∀ n, katoTateProj28 p E n t = 0) : t = 0 := by
  apply Subtype.ext
  funext n
  exact Subtype.ext (h n)

theorem katoTateActualSeparated28 (x : katoTateActual28 p E)
    (hx : ∀ n : ℕ, ∃ y : katoTateActual28 p E, (p ^ n : ℕ) • y = x) : x = 0 :=
  katoTateSeparated28 p (katoTateProj28 p E) (fun n t => (t.val n).property)
    (katoTateDetect28 p E) x hx

#print axioms katoTateActualSeparated28
end Q484.Signed
