import JZShiftMinor
namespace Q484.Main
open Finset Module Submodule
open scoped Classical
variable {K I J : Type} [Field K] [Fintype I] [DecidableEq I] [Fintype J]

theorem jaa_column_span (M : Matrix I J K) (hs : Function.Surjective M.mulVec) :
    Submodule.span K (Set.range fun j => fun i => M i j) = ⊤ := by
  apply top_unique
  intro y _
  obtain ⟨x, rfl⟩ := hs y
  have he : M.mulVec x = ∑ j, x j • (fun i => M i j) := by
    funext i
    rw [Finset.sum_apply]
    change (∑ j, M i j * x j) = ∑ j, x j * M i j
    exact Finset.sum_congr rfl fun j _ => mul_comm _ _
  rw [he]
  exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨j, rfl⟩)

theorem jaa_selected_basis (M : Matrix I J K) (hs : Function.Surjective M.mulVec) :
    ∃ e : I ↪ J, ∃ b : Module.Basis I K (I → K), ∀ j i, b j i = M i (e j) := by
  let v : J → I → K := fun j i => M i j
  obtain ⟨δ, a, ha, hspan, hi⟩ := exists_linearIndependent' K v
  letI : Finite δ := Finite.of_injective a ha
  letI : Fintype δ := Fintype.ofFinite δ
  have ht : ⊤ ≤ Submodule.span K (Set.range (v ∘ a)) := by
    rw [hspan]
    exact le_of_eq (jaa_column_span M hs).symm
  let B : Module.Basis δ K (I → K) := Module.Basis.mk hi ht
  let f : δ ≃ I := Fintype.equivOfCardEq (by
    rw [← Module.finrank_eq_card_basis B, Module.finrank_pi])
  refine ⟨⟨a ∘ f.symm, ha.comp f.symm.injective⟩, B.reindex f, ?_⟩
  intro j i
  rw [Module.Basis.reindex_apply]
  simp [B, v, Function.comp_def]

theorem jaa_selected_det (M : Matrix I J K) (hs : Function.Surjective M.mulVec) :
    ∃ e : I ↪ J, (M.submatrix id e).det ≠ 0 := by
  obtain ⟨e, b, hb⟩ := jaa_selected_basis M hs
  exact ⟨e, jz_minor_of_basis M e b hb⟩

theorem jaa_selected_height {W : Type} [Fintype W] (L g : ℕ)
    (M : ↥((univ : Finset (Fin L)).powersetCard (g+1)) → Matrix I J K)
    (hs : ∀ t, Function.Surjective (M t).mulVec)
    (ab : W → K →*₀ ℝ) (weight : W → ℝ) (hw : ∀ w, 0 ≤ weight w)
    (C : ℝ) (hC : 0 ≤ C)
    (pf : ∀ d : K, d ≠ 0 → ∑ w, weight w * Real.log (ab w d) = 0)
    (each : ∀ t (e : I ↪ J), ((M t).submatrix id e).det ≠ 0 →
      (∑ w, weight w * max 0 (Real.log (ab w ((M t).submatrix id e).det))) ≤ C) :
    ∃ e : ↥((univ : Finset (Fin L)).powersetCard (g+1)) → (I ↪ J),
      (∀ t, ((M t).submatrix id (e t)).det ≠ 0) ∧
      (∑ w, weight w * max 0 (Real.log (ab w
        (∏ t, ((M t).submatrix id (e t)).det⁻¹)))) ≤ (L.choose (g+1) : ℝ) * C ∧
      (L.choose (g+1) : ℝ) * C ≤ (L : ℝ)^(g+1) * C := by
  choose e hn using fun t => jaa_selected_det (M t) (hs t)
  refine ⟨e, hn, ?_, ?_⟩
  · rw [← subset_cost_eq L g C]
    refine common_shift_den_height
      (fun (_ : Unit) (t : ↥((univ : Finset (Fin L)).powersetCard (g+1))) =>
        ((M t).submatrix id (e t)).det⁻¹) () (fun t => inv_ne_zero (hn t))
      ab weight hw (fun _ => C) ?_
    intro t
    rw [inverse_log_height univ weight ab _ (pf _ (hn t))]
    exact each t (e t) (hn t)
  · rw [← subset_cost_eq L g C]
    exact subset_cost_le L g C hC
end Q484.Main
#print axioms Q484.Main.jaa_selected_height
