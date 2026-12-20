import Q484.Readout.GridTube
namespace Q484.Readout
open Finset
open scoped Classical Fin.CommRing
set_option maxHeartbeats 900000
theorem chainGridBad {N q : ℕ} [NeZero N]
    (s : Fin N → Finset (Fin 2 → ZMod N))
    (hs : ∀ i, (s i).card * q * 6 ≤ Nat.card (Fin 2 → ZMod N)) :
    ∃ bad : Finset (FullGrid (Fin 2) N),
      bad.card * q ≤ Fintype.card (FullGrid (Fin 2) N) ∧
      ∀ x ∉ bad, x.2.1 ∉ s x.1 ∧ ∀ i, x.2.2 i ∉ s 0 := by
  let V := Fin 2 → ZMod N
  let G := FullGrid (Fin 2) N
  let z : Option (Fin 2) → G → V := fun j x => j.elim x.2.1 x.2.2
  let a : Option (Fin 2) → G → Fin N := fun j x => j.elim x.1 (fun _ => 0)
  let D := fun j => univ.filter fun x : G => z j x ∈ s (a j x)
  refine ⟨univ.biUnion D,?_,?_⟩
  · have point (j : Option (Fin 2)) : (D j).card * q * 6 ≤ Fintype.card G := by
      let shift := fun v : V => ((0,v,fun _ => v) : G)
      let f := fun x : G => if z j x ∈ s (a j x) then (1:ℕ) else 0
      have slice (x : G) : (∑ v, f (x + shift v)) * q * 6 ≤ Fintype.card V := by
        have eq (v : V) : z j (x + shift v) = z j x + v := by cases j <;> rfl
        have eq' (v : V) : a j (x + shift v) = a j x := by
          cases j with
          | none => exact add_zero x.1
          | some _ => rfl
        simp only [f,eq,eq']
        refine (Nat.mul_le_mul_right 6 (Nat.mul_le_mul_right q (Equiv.sum_comp (Equiv.addLeft (z j x)) (fun v => if v ∈ s (a j x) then (1:ℕ) else 0)).le)).trans ?_
        rw [← card_filter]
        simpa [Nat.card_eq_fintype_card,V] using hs (a j x)
      have ht := sum_le_sum (s := univ) (fun x _ => slice x)
      rw [← sum_mul,← sum_mul,sum_comm] at ht
      have tr (v : V) : (∑ x, f (x + shift v)) = ∑ x, f x :=
        Equiv.sum_comp (Equiv.addRight (shift v)) f
      simp only [tr,sum_const,card_univ,smul_eq_mul,mul_assoc] at ht
      rw [mul_comm (Fintype.card G)] at ht
      apply Nat.le_of_mul_le_mul_left _ (Fintype.card_pos (α := V))
      unfold D
      rw [card_filter,mul_assoc,← mul_assoc]
      simpa only [f,mul_assoc] using ht
    have tot := sum_le_sum (s := univ) (fun j _ => point j)
    rw [← sum_mul,← sum_mul,sum_const,card_univ,smul_eq_mul] at tot
    have sub : (univ.biUnion D).card ≤ ∑ j, (D j).card := card_biUnion_le
    have ht := (Nat.mul_le_mul_right 6 (Nat.mul_le_mul_right q sub)).trans tot
    simp only [Fintype.card_option,Fintype.card_fin] at ht
    change _ ≤ Fintype.card G
    omega
  · intro x hx
    have h (j : Option (Fin 2)) : z j x ∉ s (a j x) :=
      fun h => hx (mem_biUnion.mpr ⟨j,mem_univ _,mem_filter.mpr ⟨mem_univ _,h⟩⟩)
    exact ⟨h none,fun i => h (some i)⟩
#print axioms chainGridBad
end Q484.Readout
