import Q484.MixedSlots.FirstPeriodPointKernel
import Q484.Crystal.ExceptionNeroFirstPeriodKernelSwap
import Q484.Crystal.ExceptionNeroFirstIsogeny

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy

variable {D : Type*} [AddCommGroup D]

def firstPeriodPointMaps (J w : D →+ D) : Fin 4 → D →+ D :=
  ![(-4 : ℤ) • AddMonoidHom.id D + (3 : ℤ) • J, AddMonoidHom.id D,
    (-4 : ℤ) • AddMonoidHom.id D - (3 : ℤ) • J,
    (-13 : ℤ) • AddMonoidHom.id D + (3 : ℤ) • (w.comp J)]

theorem firstPeriodPointOrder (J w : D →+ D)
    (jj : ∀ x, J (J x) = -x) (ww : ∀ x, w (w x) = (-3 : ℤ) • x)
    (anti : ∀ x, J (w x) = -w (J x))
    (sur25 : Function.Surjective (fun x : D => (25 : ℕ) • x))
    (sur196 : Function.Surjective (fun x : D => (196 : ℕ) • x))
    (card25 : Nat.card {x : D // (25 : ℕ) • x = 0} = 25 ^ 2)
    (card196 : Nat.card {x : D // (196 : ℕ) • x = 0} = 196 ^ 2) :
    ∀ j, Nat.card (firstPeriodPointMaps J w j).ker = firstDenominator j ^ 2 := by
  let A := firstPeriodPointMaps J w 0
  let B := firstPeriodPointMaps J w 2
  let C := firstPeriodPointMaps J w 3
  let E := (-13 : ℤ) • AddMonoidHom.id D - (3 : ℤ) • (w.comp J)
  have a (x : D) : A x = (-4 : ℤ) • x + (3 : ℤ) • J x := rfl
  have b (x : D) : B x = (-4 : ℤ) • x - (3 : ℤ) • J x := rfl
  have c (x : D) : C x = (-13 : ℤ) • x + (3 : ℤ) • w (J x) := rfl
  have e (x : D) : E x = (-13 : ℤ) • x - (3 : ℤ) • w (J x) := rfl
  have ba (x : D) : B (A x) = (25 : ℕ) • x := by
    rw [b, a, map_add, map_zsmul, map_zsmul, jj]
    abel
  have ab (x : D) : A (B x) = (25 : ℕ) • x := by
    rw [a, b, map_sub, map_zsmul, map_zsmul, jj]
    abel
  have eq25 := firstPeriodKernelSwap25 A B w
    (fun x => by rw [b, a, anti, map_add, map_zsmul, map_zsmul]; abel)
    (fun x => by rw [a, b, anti, map_sub, map_zsmul, map_zsmul]; abel)
    ww ba ab
  have ec (x : D) : E (C x) = (196 : ℕ) • x := by
    simp only [e, c, map_add, map_zsmul, anti, jj, map_neg, neg_neg, ww]
    abel
  have ce (x : D) : C (E x) = (196 : ℕ) • x := by
    simp only [e, c, map_sub, map_zsmul, anti, jj, map_neg, neg_neg, ww]
    abel
  have eq196 := firstPeriodKernelSwap196 C E J
    (fun x => by simp only [e, c, map_add, map_zsmul, anti, jj, map_neg]; abel)
    (fun x => by simp only [e, c, map_sub, map_zsmul, anti, jj, map_neg]; abel) jj
  have hA := firstPeriodPointKernel A B 25 ba (by
    intro y
    obtain ⟨x, hx⟩ := sur25 y
    exact ⟨B x, (ab x).trans hx⟩) card25 eq25
  have hC := firstPeriodPointKernel C E 196 ec (by
    intro y
    obtain ⟨x, hx⟩ := sur196 y
    exact ⟨E x, (ce x).trans hx⟩) card196 eq196
  intro j
  fin_cases j
  · exact hA
  · change Nat.card (AddMonoidHom.id D).ker = 1
    have h : (AddMonoidHom.id D).ker = ⊥ := by ext x; simp
    rw [h]
    exact Nat.card_unique
  · exact eq25.symm.trans hA
  · exact hC

#print axioms firstPeriodPointOrder
end Q484.MixedSlots
