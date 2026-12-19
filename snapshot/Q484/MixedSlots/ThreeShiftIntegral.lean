import Q484.MixedSlots.ThreeShiftInverse

namespace Q484.MixedSlots
open Filter

theorem threeShiftIntegralOne (B : Matrix (Fin 2) (Fin 2) ℤ)
    (m : ℕ) (R : Matrix (Fin 2) (Fin 2) ℚ)
    (h : B.map (Int.castRingHom ℚ) = (m : ℚ) • R) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime],
      B.map (Int.castRingHom (ZMod l)) =
        (m : ZMod l) • R.map (fun q => (q.num : ZMod l) / (q.den : ZMod l)) := by
  have large : ∀ᶠ l : ℕ in atTop, ∀ i j, (R i j).den < l :=
    eventually_all.mpr fun i => eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [large] with l hl
  intro inst
  ext i j
  have hij := congrArg (fun A : Matrix (Fin 2) (Fin 2) ℚ => A i j) h
  change (B i j : ℚ) = (m : ℚ) * R i j at hij
  change (B i j : ZMod l) = (m : ZMod l) * (((R i j).num : ZMod l) / ((R i j).den : ZMod l))
  have hb : reduces (B i j : ℚ) (B i j : ZMod l) :=
    ⟨B i j, 1, by simp, by simp, by simp⟩
  have hm : reduces (m : ℚ) (m : ZMod l) :=
    ⟨m, 1, by simp, by simp, by simp⟩
  rw [hij] at hb
  exact reducesUnique hb (reducesMul hm (reducesRat _ (hl i j)))

theorem threeShiftIntegral (B : Fin 3 → Matrix (Fin 2) (Fin 2) ℤ)
    (m : Fin 3 → ℕ) (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
    (hm : ∀ i, 0 < m i)
    (h : ∀ i, (B i).map (Int.castRingHom ℚ) = (m i : ℚ) • R i) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (i : Fin 3),
      (¬ l ∣ m i) ∧ (B i).map (Int.castRingHom (ZMod l)) =
        (m i : ZMod l) • (R i).map (fun q => (q.num : ZMod l) / (q.den : ZMod l)) := by
  filter_upwards [eventually_all.mpr (fun i => eventually_gt_atTop (m i)),
    eventually_all.mpr (fun i => threeShiftIntegralOne (B i) (m i) (R i) (h i))] with l large eq
  intro inst i
  exact ⟨fun hd => (Nat.not_le.mpr (large i)) (Nat.le_of_dvd (hm i) hd), eq i⟩

#print axioms threeShiftIntegralOne
#print axioms threeShiftIntegral
end Q484.MixedSlots
