import JYShiftHeight

namespace Q484.Main
open Finset
open scoped Classical

variable {W K : Type} [Field K]

theorem shift_log_product_formula (places : Finset W) (weight : W → ℝ)
    (ab : W → K →*₀ ℝ) (x : K) (hx : x ≠ 0)
    (hpos : ∀ w, ∀ y : K, y ≠ 0 → 0 < ab w y)
    (hprod : ∏ w ∈ places, (ab w x) ^ (weight w) = (1 : ℝ)) :
    ∑ w ∈ places, weight w * Real.log (ab w x) = 0 := by
  have hne : ∀ w ∈ places, (ab w x) ^ (weight w) ≠ (0 : ℝ) :=
    fun w _ => (Real.rpow_pos_of_pos (hpos w x hx) _).ne'
  calc
    _ = ∑ w ∈ places, Real.log ((ab w x) ^ (weight w)) := by
      refine Finset.sum_congr rfl ?_
      intro w _
      rw [Real.log_rpow (hpos w x hx)]
    _ = Real.log (∏ w ∈ places, (ab w x) ^ (weight w)) := (Real.log_prod hne).symm
    _ = 0 := by rw [hprod, Real.log_one]

theorem shift_log_on_common_places (places : Finset W) (weight : W → ℝ)
    (ab : W → K →*₀ ℝ) (support : K → Finset W)
    (hpos : ∀ w, ∀ y : K, y ≠ 0 → 0 < ab w y)
    (hoff : ∀ x : K, x ≠ 0 → ∀ w ∉ support x, ab w x = 1)
    (hprod : ∀ x : K, x ≠ 0 → ∏ w ∈ support x, (ab w x) ^ (weight w) = (1 : ℝ))
    (x : K) (hx : x ≠ 0) (hs : support x ⊆ places) :
    ∑ w : ↥places, weight w.val * Real.log (ab w.val x) = 0 := by
  change ∑ w ∈ places.attach, weight w.val * Real.log (ab w.val x) = 0
  rw [Finset.sum_attach places (fun w => weight w * Real.log (ab w x))]
  refine Eq.trans (Finset.sum_subset hs ?_).symm
    (shift_log_product_formula (support x) weight ab x hx hpos (hprod x hx))
  intro w _ hw
  simp [hoff x hx w hw]

theorem shift_det_common_height {Row n : Type} [Fintype n] [DecidableEq n]
    (L g : ℕ) (M : (Fin L → Row) → Finset (Fin L) → Matrix n n K)
    (s : Fin L → Row)
    (hn : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1), (M s t).det ≠ 0)
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (support : K → Finset W)
    (hpos : ∀ w, ∀ y : K, y ≠ 0 → 0 < ab w y)
    (hoff : ∀ x : K, x ≠ 0 → ∀ w ∉ support x, ab w x = 1)
    (hprod : ∀ x : K, x ≠ 0 → ∏ w ∈ support x, (ab w x) ^ (weight w) = (1 : ℝ))
    (places : Finset W)
    (hs : ((univ : Finset (Fin L)).powersetCard (g+1)).biUnion
      (fun t => support (M s t).det) ⊆ places)
    (C : ℝ) (hC : 0 ≤ C)
    (each : ∀ t ∈ (univ : Finset (Fin L)).powersetCard (g+1),
      (∑ w : ↥places, weight w.val * max 0 (Real.log (ab w.val (M s t).det))) ≤ C) :
    (∑ w : ↥places, weight w.val * max 0 (Real.log (ab w.val
      (∏ t : ↥((univ : Finset (Fin L)).powersetCard (g+1)), (M s t.val).det⁻¹)))) ≤
      (L.choose (g+1) : ℝ) * C ∧
    (L.choose (g+1) : ℝ) * C ≤ (L : ℝ) ^ (g+1) * C := by
  refine shift_inverse_den_height L g (fun r t => (M r t).det) s hn
    (fun w : ↥places => ab w.val) (fun w => weight w.val) (fun w => hw w.val)
    C hC ?_ each
  intro t ht
  exact shift_log_on_common_places places weight ab support hpos hoff hprod
    (M s t).det (hn t ht) (fun _ hw' => hs (Finset.mem_biUnion.mpr ⟨t, ht, hw'⟩))

end Q484.Main
