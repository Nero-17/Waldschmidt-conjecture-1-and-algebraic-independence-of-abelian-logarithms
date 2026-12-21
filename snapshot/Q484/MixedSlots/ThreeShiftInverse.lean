import Q484.MixedSlots.ThreeShiftClear

namespace Q484.MixedSlots
open Filter
set_option maxHeartbeats 1000000

theorem reducesUnique {l : ℕ} [Fact l.Prime] {x : ℚ} {z w : ZMod l}
    (hz : reduces x z) (hw : reduces x w) : z = w := by
  obtain ⟨a,b,hb,hx,hz⟩ := hz
  obtain ⟨c,e,he,hy,hw⟩ := hw
  have hq : (a : ℚ) * e = (c : ℚ) * b := by
    rw [← hx, ← hy]
    ring
  have hi : a * e = c * b := by exact_mod_cast hq
  have h := congrArg (Int.castRingHom (ZMod l)) hi
  simp only [map_mul,Int.coe_castRingHom] at h
  apply mul_left_cancel₀ (mul_ne_zero hb he)
  linear_combination (e : ZMod l) * hz - (b : ZMod l) * hw + h

theorem threeShiftMul {m n k : ℕ}
    (A : Fin 3 → Matrix (Fin m) (Fin n) ℚ)
    (B : Fin 3 → Matrix (Fin n) (Fin k) ℚ) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (i : Fin 3),
      (A i * B i).map (fun q => (q.num : ZMod l) / q.den) =
      (A i).map (fun q => (q.num : ZMod l) / q.den) *
        (B i).map (fun q => (q.num : ZMod l) / q.den) := by
  have large {r s : ℕ} (D : Fin 3 → Matrix (Fin r) (Fin s) ℚ) :
      ∀ᶠ l : ℕ in atTop, ∀ a i j, (D a i j).den < l :=
    eventually_all.mpr fun a => eventually_all.mpr fun i =>
      eventually_all.mpr fun j => eventually_gt_atTop _
  filter_upwards [large A, large B, large (fun i => A i * B i)] with l ha hb hc
  intro hl i
  ext r s
  rw [Matrix.map_apply]
  apply reducesUnique (reducesRat _ (hc i r s))
  simp only [Matrix.mul_apply, Matrix.map_apply]
  apply reducesSum
  intro t
  exact reducesMul (reducesRat _ (ha i r t)) (reducesRat _ (hb i t s))

theorem threeShiftInverse (R : Fin 3 → Matrix (Fin 2) (Fin 2) ℚ)
    (hr : ∀ i, (R i).det ≠ 0) :
    ∀ᶠ l : ℕ in atTop, ∀ [Fact l.Prime] (i : Fin 3),
      (R i).map (fun q => (q.num : ZMod l) / q.den) *
        ((R i)⁻¹).map (fun q => (q.num : ZMod l) / q.den) = 1 := by
  filter_upwards [threeShiftMul R (fun i => (R i)⁻¹)] with l h
  intro hl i
  rw [← h i, Matrix.mul_nonsing_inv _ (isUnit_iff_ne_zero.mpr (hr i))]
  ext r s
  by_cases e : r = s <;> simp [Matrix.one_apply, e]

#print axioms threeShiftMul
#print axioms threeShiftInverse
end Q484.MixedSlots
