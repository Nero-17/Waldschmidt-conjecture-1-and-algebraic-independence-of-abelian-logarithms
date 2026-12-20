import Q484.SingleCrystal.ModelBudget

namespace Q484.SingleCrystal
open Q484.Tensor Q484.Smooth Q484.Criterion Q484.Spectral Real
open scoped Classical

theorem stationWordTarget {H m N s U : ℕ} {F : Type} [Field F] [NumberField F]
    (tensor : sliceWords m s × sliceEndpoint H m N s × sliceEndpoint H m N s → F)
    (σ : F →ₐ[ℚ] ℂ)
    (h : Real.sqrt (∑ a, ‖σ (tensor a) - exactTest N s m H a‖^2) ≤
      1 / (2 : ℝ)^(U^400) * Real.sqrt (∑ a, ‖exactTest N s m H a‖^2)) :
    ∃ Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))),
    (∀ a b, ‖Z₀ (a,b)‖ ≤ 1) ∧
    ∀ i j, ‖stationIdentity i j - σ (tensor (sliceCoords H m N s (i,j)))‖ ≤
      (2:ℝ)^(-((U:ℝ)^400))*‖Z₀‖ := by
  let Z₀ : EuclideanSpace ℂ ((Fin 3 → Fin (m*s) → Fin 2) × (Fin 2 → Fin (Fintype.card (sliceData H m N s)))) :=
    WithLp.toLp 2 (fun a => exactTest N s m H (sliceCoords H m N s a))
  refine ⟨Z₀,?_,?_⟩
  · intro a b
    change ‖exactTest N s m H _‖ ≤ 1
    unfold exactTest
    split_ifs <;> simp
  have hz : ‖Z₀‖ = Real.sqrt (∑ a, ‖exactTest N s m H a‖^2) := by
    rw [EuclideanSpace.norm_eq]
    congr 1
    exact Fintype.sum_equiv (sliceCoords H m N s) _ _ (fun _ => rfl)
  intro i j
  rw [hz, Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2), ← Nat.cast_pow, Real.rpow_natCast,
    ← one_div, ← sliceIdentity (H := H) (m := m) (N := N) (s := s), norm_sub_rev]
  let f := fun a => ‖σ (tensor a) - exactTest N s m H a‖
  let p := sliceCoords H m N s (i,j)
  have hp : f p ^ 2 ≤ ∑ a, f a ^ 2 :=
    Finset.single_le_sum (f := fun a => f a ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ p)
  have hs := Real.sqrt_le_sqrt hp
  rw [Real.sqrt_sq (show 0 ≤ f p from norm_nonneg _)] at hs
  exact hs.trans h

#print axioms stationWordTarget
end Q484.SingleCrystal
