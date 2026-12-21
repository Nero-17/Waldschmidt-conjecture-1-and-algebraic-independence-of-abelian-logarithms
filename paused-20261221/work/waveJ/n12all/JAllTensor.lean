import Q484.OneEquation.OneEquation

namespace Q484.OneEquation

theorem shared_tensor_block_cancel {R ι κ : Type*} [CommRing R] [IsDomain R]
    {x y : ι → R} {w : κ → R} (hw : w ≠ 0) :
    ((∀ i j, x i * w j = y i * w j) ↔ x = y) ∧
    ((∀ j i, w j * x i = w j * y i) ↔ x = y) := by
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  constructor
  · exact ⟨fun h => funext fun i => mul_right_cancel₀ hj (h i j),
      fun h => by subst y; intros; rfl⟩
  · exact ⟨fun h => funext fun i => mul_left_cancel₀ hj (h j i),
      fun h => by subst y; intros; rfl⟩

theorem shared_tensor_power_cancel {R ι κ : Type*} [CommRing R] [IsDomain R]
    {x y : ι → R} {w : κ → R} (hw : w ≠ 0) (k : ℕ) :
    ((∀ i (a : Fin k → κ), x i * (∏ t, w (a t)) = y i * (∏ t, w (a t))) ↔ x = y) ∧
    ((∀ (a : Fin k → κ) i, (∏ t, w (a t)) * x i = (∏ t, w (a t)) * y i) ↔ x = y) := by
  apply shared_tensor_block_cancel (w := fun a : Fin k → κ => ∏ t, w (a t))
  obtain ⟨j, hj⟩ : ∃ j, w j ≠ 0 := by
    by_contra! h
    exact hw (funext h)
  intro h
  have hz : (∏ _ : Fin k, w j) = 0 := congrFun h (fun _ => j)
  exact (Finset.prod_ne_zero_iff.mpr (fun _ _ => hj)) hz

end Q484.OneEquation
