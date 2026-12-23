import JV10Weight1812
import JAB12N5A2
namespace Q484.Tensor
open Module
open scoped Classical
set_option maxHeartbeats 2000000

theorem physicalStationDefectAB {K X Register Shift ι : Type} [Field K] [Fintype X]
    (S : Finset X)
    (theta ideal : Bool → Module.End K (supportBoxAB (K := K) S))
    (shift localShift : Register → Shift → Module.End K (supportBoxAB (K := K) S))
    (I : Finset ι) (w : ι → K) (word : ι → List (Bool ⊕ (Register × Shift)))
    (A B : Module.End K (supportBoxAB (K := K) S))
    (R length defect correction : ℕ) (hn : I.card ≤ 3*R)
    (hl : ∀ i ∈ I, (word i).length ≤ length)
    (hc : finrank K (LinearMap.range (A-B)) ≤ correction)
    (ht : ∀ b, finrank K (LinearMap.range (theta b - ideal b)) ≤ defect)
    (hs : ∀ r a, finrank K (LinearMap.range (shift r a - localShift r a)) ≤ defect) :
    let box := supportBoxAB (K := K) S
    finrank K (LinearMap.range
      ((A + ∑ i ∈ I, w i • boxWord1712 box theta shift (word i)) -
       (B + ∑ i ∈ I, w i • boxWord1712 box ideal localShift (word i)))) ≤
      correction + 3*R*(length*defect) := by
  intro box
  let cost := fun j : Bool ⊕ (Register × Shift) => finrank K (LinearMap.range
        (Sum.elim theta (fun u : Register × Shift => shift u.1 u.2) j -
         Sum.elim ideal (fun u : Register × Shift => localShift u.1 u.2) j))
  have unitCost (j) : cost j ≤ defect := by
    cases j with
    | inl b => exact ht b
    | inr u => exact hs u.1 u.2
  have listCost (l : List (Bool ⊕ (Register × Shift))) :
      (l.map cost).sum ≤ l.length * defect := by
    induction l with
    | nil => simp
    | cons a l ih =>
      rw [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul,Nat.add_comm (_ * defect)]
      exact Nat.add_le_add (unitCost a) ih
  refine (stationDefect1812 box theta ideal shift localShift I w word A B).trans
    (Nat.add_le_add hc ?_)
  calc
    _ ≤ ∑ _i ∈ I, length*defect := Finset.sum_le_sum fun i hi =>
      (listCost (word i)).trans (Nat.mul_le_mul_right defect (hl i hi))
    _ = I.card * (length*defect) := by rw [Finset.sum_const,smul_eq_mul]
    _ ≤ _ := Nat.mul_le_mul_right _ hn
end Q484.Tensor
