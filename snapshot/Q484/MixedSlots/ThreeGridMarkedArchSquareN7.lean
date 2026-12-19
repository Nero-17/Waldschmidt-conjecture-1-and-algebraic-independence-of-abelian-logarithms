import Q484.MixedSlots.ThreeGridArchExceptionalN7

namespace Q484.ChartPhysical
open NumberField

theorem threeGridMarkedArchSquareN7 (t p s xT xP xSum value : ℂ)
    (square : s^2 = xSum + xP + xT) (law : value = t+p-s) :
    ‖value‖ ≤ ‖t‖ + ‖p‖ + Real.sqrt (3 * max ‖xSum‖ (max ‖xP‖ ‖xT‖)) := by
  let R := max ‖xSum‖ (max ‖xP‖ ‖xT‖)
  have h : ‖s‖ ^ 2 ≤ 3 * R := by
    rw [← norm_pow, square]
    have a : ‖xSum‖ ≤ R := le_max_left _ _
    have b : ‖xP‖ ≤ R := (le_max_left _ _).trans (le_max_right _ _)
    have c : ‖xT‖ ≤ R := (le_max_right _ _).trans (le_max_right _ _)
    exact (norm_add_le _ _).trans ((add_le_add (norm_add_le _ _) le_rfl).trans
      (by linarith))
  have hs := Real.sqrt_le_sqrt h
  rw [Real.sqrt_sq (norm_nonneg s)] at hs
  rw [law]
  exact (norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) hs)

theorem threeGridMarkedArchExceptionN7 {K A G W ι : Type} [Field K] [NumberField K]
    (bad : W → Finset G) (place : InfinitePlace K → W) (row : InfinitePlace K → A → G)
    (x : A → ι × Fin 3 → K) (envelope : A → InfinitePlace K → ℝ)
    (positive : ∀ v y, row v y ∈ bad (place v) → 1 ≤ envelope y v)
    (data : ∀ v y, row v y ∈ bad (place v) → ∀ i,
      ∃ t p s xT xP : ℂ,
        s^2 = v.embedding (x y (i,0)) + xP + xT ∧
        v.embedding (x y (i,2)) = t+p-s ∧
        ‖v.embedding (x y (i,0))‖ ≤ envelope y v ∧
        ‖v.embedding (x y (i,1))‖ ≤ envelope y v ∧
        ‖t‖ + ‖p‖ + Real.sqrt (3 * max ‖v.embedding (x y (i,0))‖ (max ‖xP‖ ‖xT‖)) ≤
          envelope y v) :
    ∀ v y, row v y ∈ bad (place v) →
      1 ≤ envelope y v ∧ ∀ a, ‖v.embedding (x y a)‖ ≤ envelope y v := by
  intro v y hy
  refine ⟨positive v y hy, ?_⟩
  rintro ⟨i,j⟩
  obtain ⟨t,p,s,xT,xP,square,law,hx,hd,hb⟩ := data v y hy i
  fin_cases j
  · exact hx
  · exact hd
  · exact (threeGridMarkedArchSquareN7 t p s xT xP _ _ square law).trans hb

#print axioms threeGridMarkedArchExceptionN7
end Q484.ChartPhysical
