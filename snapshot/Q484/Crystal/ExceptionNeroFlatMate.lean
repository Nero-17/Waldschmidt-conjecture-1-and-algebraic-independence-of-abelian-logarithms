import Q484.Crystal.ExceptionNeroGateFlat
import Q484.Crystal.ExceptionNeroConcreteMate
import Q484.Crystal.ExceptionNeroGateMate
import Q484.Crystal.ExceptionNeroModeColumn

namespace Q484.Crystal
open Finset
noncomputable section
variable {I L : Type} [DecidableEq I] [Field L] {k : ℕ}

def neroFlatFlip : (Fin k → Fin 2) ≃ (Fin k → Fin 2) where
  toFun u j := 1 - u j
  invFun u j := 1 - u j
  left_inv u := by funext j; change 1 - (1 - u j) = u j; abel
  right_inv u := by funext j; change 1 - (1 - u j) = u j; abel

def neroFlatMate (bar : L ≃+* L) (Φ : (Fin k → Fin 2) → L) (u : Fin k → Fin 2) :=
  (-1 : L)^(k/2) * bar (Φ (neroFlatFlip u))

variable (word : Fin k → I × Fin 4) (bar : L ≃+* L) (Φ : (Fin k → Fin 2) → L)
    (bal : ∀ u, Φ u ≠ 0 → ∀ i, (∑ j, if (word j).1 = i then
      (if u j = 0 then (1 : ℤ) else -1) else 0) = 0)

include bal in
theorem exceptionNeroFlatMateBal (u : Fin k → Fin 2) (hu : neroFlatMate bar Φ u ≠ 0)
    (i : I) : (∑ j, if (word j).1 = i then
      (if u j = 0 then (1 : ℤ) else -1) else 0) = 0 := by
  have hn : Φ (neroFlatFlip u) ≠ 0 := fun h => hu (by simp [neroFlatMate,h])
  refine Eq.trans ?_ ((congrArg Neg.neg (bal _ hn i)).trans neg_zero)
  rw [← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  by_cases h : (word j).1 = i
  · simp only [if_pos h,show neroFlatFlip u j = 1 - u j from rfl]
    generalize u j = t
    fin_cases t <;> decide
  · simp [h]

include bal in
private theorem flatHalf [Fintype I] (u : Fin k → Fin 2) (hu : Φ u ≠ 0) :
    (univ.filter fun j => u j = 1).card = k / 2 := by
  have h := Finset.sum_eq_zero (s := univ) (fun i _ => bal u hu i)
  rw [Finset.sum_comm] at h
  simp only [Finset.sum_ite_eq, Finset.mem_univ, if_true] at h
  rw [exceptionNeroSignSum, sub_eq_zero] at h
  have eq : (univ.filter fun j => u j = 0).card = (univ.filter fun j => u j = 1).card := by
    exact_mod_cast h
  have split := Finset.card_filter_add_card_filter_not (s := univ) (fun j => u j = 0)
  have neg : (fun j => u j ≠ 0) = (fun j => u j = 1) := by
    funext j
    apply propext
    generalize u j = t
    fin_cases t <;> decide
  simp only [neg,eq,card_univ,Fintype.card_fin] at split
  omega

include bal in
theorem exceptionNeroFlatMate [Fintype I] [CharZero L]
    (hb : ∀ x, bar (bar x) = x) (w : L) (hw : w^2 = -3) (hbar : bar w = -w)
    (G : I → NeroSL L) (a : Fin k → Fin 2) :
    let p := neroConcreteNormalize (neroConcreteP w)
    let q := neroConcreteNormalize (neroConcreteQ w)
    let B := fun l : I × Fin 4 => neroModeMatrix p q l.2
    bar (neroGateFlatRead word Φ (fun l => B l * (neroMateSL bar (G l.1)).val) a) =
      neroGateFlatRead word (neroFlatMate bar Φ) (fun l => B l * (G l.1).val) a := by
  intro p q B
  have step (l : I × Fin 4) (i j : Fin 2) :
      bar ((B l * (neroMateSL bar (G l.1)).val) i j) =
      (if i = 1 then (-1 : L) else 1) * (B l * (G l.1).val) (1-i) j := by
    have eq : q l.2 = (-bar (p l.2).2, bar (p l.2).1) :=
      (exceptionNeroConcreteMate bar w hw hbar l.2).1
    fin_cases i <;> norm_num [B,neroModeMatrix,neroMateSL,Matrix.mul_apply,
      Matrix.vecMul,dotProduct,Fin.sum_univ_two,eq,hb] <;> ring
  unfold neroGateFlatRead
  rw [map_sum]
  conv_rhs => rw [← Equiv.sum_comp neroFlatFlip]
  refine Finset.sum_congr rfl fun u _ => ?_
  have inv : neroFlatFlip (neroFlatFlip u) = u := neroFlatFlip.left_inv u
  simp only [neroFlatMate, inv, map_mul, map_prod, step, prod_mul_distrib]
  by_cases hu : Φ u = 0
  · simp [hu]
  · rw [← Finset.prod_filter, Finset.prod_const, flatHalf word Φ bal u hu]
    change bar (Φ u) * ((-1 : L)^(k/2) * _) = _ * _
    rw [← mul_assoc, mul_comm (bar (Φ u))]
    <;> rfl

#print axioms exceptionNeroFlatMate
end
end Q484.Crystal
