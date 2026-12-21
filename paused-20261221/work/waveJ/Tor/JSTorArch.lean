import JSTorFinite
import JSTorRates
import JLTorGridPower
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Q484.Geometry
open scoped CategoryTheory.MonObj Classical
namespace Q484.Local
variable {K L : Type} [Field K] [Field L]
    (A : AbelianVariety K) (s : Spec (.of L) ⟶ Spec (.of K)) (N : ℕ)
    [Fintype (fwPointKernel A s N)]
noncomputable def fwArchBad (b : Over.mk s ⟶ A.variety)
    (height : (Over.mk s ⟶ A.variety) → ℝ) : Finset (fwPointKernel A s N) :=
  Finset.univ.filter (fun t : fwPointKernel A s N => height (t.val * b) ≤ 1 / (N : ℝ))
theorem fwArchBad_bound {Idx : Type} (b : Idx → (Over.mk s ⟶ A.variety))
    (height : Idx → (Over.mk s ⟶ A.variety) → ℝ) (r : ℝ) (hr : 0 ≤ r)
    (h : ∀ j, ∃ T : Finset (Over.mk s ⟶ A.variety),
      (∀ x : Over.mk s ⟶ A.variety, x ^ N = b j ^ N →
        height j x ≤ 1 / (N : ℝ) → x ∈ T) ∧
      (T.card : ℝ) ≤ r * Fintype.card (fwPointKernel A s N)) :
    ∃ P : ℕ, (∀ j, (fwArchBad A s N (b j) (height j)).card ≤ P) ∧
      (P : ℝ) / Fintype.card (fwPointKernel A s N) ≤ r := by
  have hc (j : Idx) : ((fwArchBad A s N (b j) (height j)).card : ℝ) ≤
      r * Fintype.card (fwPointKernel A s N) := by
    obtain ⟨T, ht, hsize⟩ := h j
    have hh : (fwArchBad A s N (b j) (height j)).card ≤ T.card := by
      apply Finset.card_le_card_of_injOn (fun t : fwPointKernel A s N => t.val * b j)
      · intro t hm
        exact ht _ (fwPoint_translate_pow A s N (b j) t) (Finset.mem_filter.mp hm).2
      · exact (fwPoint_translate_injective A s N (b j)).injOn
    exact (Nat.cast_le.mpr hh).trans hsize
  obtain ⟨hp, _, hratio⟩ := fwProjectedFloorBudget
    (fun j => fwArchBad A s N (b j) (height j)) r hr hc
  exact ⟨_, hp, hratio⟩
end Q484.Local
