import Q484.MixedSlots.FirstPeriodPointNative

namespace Q484.MixedSlots
open Q484.Crystal.NeroFirstCopy
variable {D : Type*} [AddCommGroup D]

def firstPeriodPointAdj (J w : D →+ D) : Fin 4 → D →+ D :=
  ![firstPeriodPointMaps J w 2, AddMonoidHom.id D, firstPeriodPointMaps J w 0,
    (-13 : ℤ) • AddMonoidHom.id D - (3 : ℤ) • (w.comp J)]

theorem firstPeriodBetaPair (J w : D →+ D)
    (jj : ∀ x, J (J x) = -x) (ww : ∀ x, w (w x) = (-3 : ℤ) • x)
    (anti : ∀ x, J (w x) = -w (J x)) (j : Fin 4) (x : D) :
    firstPeriodPointMaps J w j (firstPeriodPointAdj J w j x) =
      (firstDenominator j ^ 2) • x := by
  let A := firstPeriodPointMaps J w 0
  let B := firstPeriodPointMaps J w 2
  let C := firstPeriodPointMaps J w 3
  let E := firstPeriodPointAdj J w 3
  have a (y : D) : A y = (-4 : ℤ) • y + (3 : ℤ) • J y := rfl
  have b (y : D) : B y = (-4 : ℤ) • y - (3 : ℤ) • J y := rfl
  have c (y : D) : C y = (-13 : ℤ) • y + (3 : ℤ) • w (J y) := rfl
  have e (y : D) : E y = (-13 : ℤ) • y - (3 : ℤ) • w (J y) := rfl
  fin_cases j
  · change A (B x) = (25 : ℕ) • x
    rw [a, b, map_sub, map_zsmul, map_zsmul, jj]
    abel
  · change x = (1 : ℕ) • x
    rw [one_smul]
  · change B (A x) = (25 : ℕ) • x
    rw [b, a, map_add, map_zsmul, map_zsmul, jj]
    abel
  · change C (E x) = (196 : ℕ) • x
    simp only [e, c, map_sub, map_zsmul, anti, jj, map_neg, neg_neg, ww]
    abel

#print axioms firstPeriodBetaPair
end Q484.MixedSlots
