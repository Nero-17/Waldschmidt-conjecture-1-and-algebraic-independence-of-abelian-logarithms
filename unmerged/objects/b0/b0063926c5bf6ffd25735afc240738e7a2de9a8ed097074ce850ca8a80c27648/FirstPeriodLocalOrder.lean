import Q484.MixedSlots.FirstPeriodPointOrder
import Q484.MixedSlots.FirstPeriodLocalSur

namespace Q484.MixedSlots
open Q484.Height Q484.Crystal.NeroFirstCopy

theorem firstPeriodLocalKernel {D : Type*} [AddCommGroup D]
    (A B : D →+ D) (n : ℕ) (hcomp : ∀ x, B (A x) = n • x)
    (hs : ∀ y : B.ker, ∃ x, A x = y.val)
    (hcard : Nat.card {x : D // n • x = 0} = n ^ 2)
    (heq : Nat.card A.ker = Nat.card B.ker) : Nat.card A.ker = n := by
  classical
  let s (y : D) := if h : ∃ x, A x = y then h.choose else 0
  have lift (y : D) (h : ∃ x, A x = y) : A (s y) = y := by
    unfold s
    rw [dif_pos h]
    exact h.choose_spec
  have hs' (x : D) := lift (A x) ⟨x,rfl⟩
  have sec (y : B.ker) := lift y.val (hs y)
  let f : {x : D // n • x = 0} → B.ker × A.ker := fun x =>
    (⟨A x.val, (hcomp x.val).trans x.property⟩,
     ⟨x.val - s (A x.val), by
       change A (x.val - s (A x.val)) = 0
       rw [map_sub, hs', sub_self]⟩)
  let g : B.ker × A.ker → {x : D // n • x = 0} := fun y =>
    ⟨y.2.val + s y.1.val, by
      have h : A y.2.val = 0 := y.2.property
      rw [← hcomp, map_add, h, zero_add, sec]
      exact y.1.property⟩
  have hl : Function.LeftInverse g f := by
    intro x
    apply Subtype.ext
    exact sub_add_cancel _ _
  have hr : Function.RightInverse g f := by
    intro y
    have h : A y.2.val = 0 := y.2.property
    apply Prod.ext
    · apply Subtype.ext
      change A (y.2.val + s y.1.val) = y.1.val
      rw [map_add, h, zero_add, sec]
    · apply Subtype.ext
      change y.2.val + s y.1.val - s (A (y.2.val + s y.1.val)) = y.2.val
      rw [map_add, h, zero_add, sec, add_sub_cancel_right]
  have hc := Nat.card_congr (show {x : D // n • x = 0} ≃ B.ker × A.ker from
    ⟨f, g, hl, hr⟩)
  rw [hcard, Nat.card_prod, ← heq, ← pow_two] at hc
  exact (Nat.pow_left_injective (by decide : 2 ≠ 0)) hc.symm

#print axioms firstPeriodLocalKernel


variable {D : Type*} [AddCommGroup D]

theorem firstPeriodLocalOrder (J w : D →+ D)
    (jj : ∀ x, J (J x) = -x) (ww : ∀ x, w (w x) = (-3 : ℤ) • x)
    (anti : ∀ x, J (w x) = -w (J x))
    (card25 : Nat.card (killedBy 25 D) = 25 ^ 2)
    (card196 : Nat.card (killedBy 196 D) = 196 ^ 2)
    (card25Sq : Nat.card (killedBy (25 ^ 2) D) = (25 ^ 2) ^ 2)
    (card196Sq : Nat.card (killedBy (196 ^ 2) D) = (196 ^ 2) ^ 2) :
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
  have hA := firstPeriodLocalKernel A B 25 ba (by
    intro y
    obtain ⟨x, hx⟩ := firstPeriodLocalSur 25 (by decide) card25 card25Sq y.val (by
      rw [← ab, show B y.val = 0 from y.property, map_zero])
    exact ⟨B x, (ab x).trans hx⟩) card25 eq25
  have hC := firstPeriodLocalKernel C E 196 ec (by
    intro y
    obtain ⟨x, hx⟩ := firstPeriodLocalSur 196 (by decide) card196 card196Sq y.val (by
      rw [← ce, show E y.val = 0 from y.property, map_zero])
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

#print axioms firstPeriodLocalOrder
end Q484.MixedSlots

