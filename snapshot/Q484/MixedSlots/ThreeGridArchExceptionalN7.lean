import Q484.MixedSlots.ThreeShiftFixedUniformN7
import Q484.MixedSlots.ThreeGridMovingTransportCostN7
namespace Q484.ChartPhysical
open NumberField Q484.Crystal
open scoped PeriodPair Classical

theorem threeGridArchExceptionalN7 {K A G W ι : Type} [Field K] [NumberField K]
    {E : W → ι → Type} [∀ w i, AddCommGroup (E w i)]
    (period : W → ι → PeriodPair) (q : ∀ w i, ℂ →+ E w i)
    (η : ∀ w i, (period w i).lattice.toAddSubgroup →+ ℂ)
    (mb mc : W → ι → ℂ) (read : ∀ w i, G → E w i)
    (bad : W → Finset G) (N : ℕ) (price : ℝ)
    (good : ∀ w g, g ∉ bad w → ∀ i, ∀ z : ℂ, q w i z = read w i g →
      ∀ v : (period w i).lattice.toAddSubgroup, v.val = N • z →
      ∀ j : Fin 3, ‖(![η w i v/N + mc w i - tracePeriodZeta (period w i) (z+mb w i),
        ℘[period w i] (z+mb w i), ℘'[period w i] (z+mb w i)] : Fin 3 → ℂ) j‖ ≤
        price * (N : ℝ)^3)
    (place : InfinitePlace K → W) (row : InfinitePlace K → A → G)
    (x : A → ι × Fin 3 → K) (envelope : A → InfinitePlace K → ℝ)
    (exception : ∀ v y, row v y ∈ bad (place v) →
      1 ≤ envelope y v ∧ ∀ a, ‖v.embedding (x y a)‖ ≤ envelope y v)
    (coords : ∀ v y, row v y ∉ bad (place v) → ∀ i,
      ∃ z : ℂ, q (place v) i z = read (place v) i (row v y) ∧
      ∃ t : (period (place v) i).lattice.toAddSubgroup, t.val = N • z ∧
      ∀ j : Fin 3, v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) j)) =
        (![η (place v) i t/N + mc (place v) i -
          tracePeriodZeta (period (place v) i) (z+mb (place v) i),
          ℘[period (place v) i] (z+mb (place v) i),
          ℘'[period (place v) i] (z+mb (place v) i)] : Fin 3 → ℂ) j) :
    let M := fun y v => if row v y ∈ bad (place v) then envelope y v
      else max 1 (price * (N : ℝ)^3)
    (∀ y v, 1 ≤ M y v) ∧ (∀ (v : InfinitePlace K) y a, ‖v.embedding (x y a)‖ ≤ M y v) := by
  intro M
  constructor
  · intro y v
    by_cases h : row v y ∈ bad (place v)
    · simpa only [M,if_pos h] using (exception v y h).1
    · simp only [M,if_neg h,le_max_iff,le_refl,true_or]
  intro v y a
  by_cases h : row v y ∈ bad (place v)
  · simpa only [M,if_pos h] using (exception v y h).2 a
  obtain ⟨i,j⟩ := a
  obtain ⟨z,hz,t,ht,eq⟩ := coords v y h i
  have hv (l : Fin 3) := good (place v) (row v y) h i z hz t ht l
  simp only [M,if_neg h]
  apply le_trans _ (le_max_right _ _)
  have aux (l : Fin 3) :
      ‖v.embedding (x y (i, (![2,0,1] : Fin 3 → Fin 3) l))‖ ≤ price * (N : ℝ)^3 := by
    rw [eq l]
    exact hv l
  fin_cases j
  · exact aux 1
  · exact aux 2
  · exact aux 0

#print axioms threeGridArchExceptionalN7
end Q484.ChartPhysical
