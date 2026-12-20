import Q484.MovingCompare.Basis

namespace Q484.MovingCompare
open Q484.Tensor Q484.Stopping Finset
open scoped Classical

variable {G : Type} {d k m : ℕ}
    {S : AddSubgroup ((Fin k → Fin d) → ZMod (m ^ k))}
    {g : G → (Matrix (Fin d) (Fin d) (ZMod (m ^ k)))ˣ}
    {direction : Fin d → ℂ} {D η : ℝ}

theorem moving_index_floor (hD : 1 ≤ D) (hi : 0 < S.index) {γ : G}
    (h : moving (m := m) S g direction D η γ) :
    D ^ (η + 2 * exponent d k * k) ≤ (S.index : ℝ) := by
  obtain ⟨W, ⟨w, hw, v, hb⟩, _⟩ := h
  have hone (j : Fin w) : 1 ≤ ‖(v j).val‖ := by
    let e := Fintype.equivFin (Fin k → Fin d)
    let x := fun r => (v j).val (e.symm r)
    have hx : x ≠ 0 := by
      intro hz
      apply v.ne_zero j
      apply Subtype.ext
      funext l
      simpa [x] using congrFun hz (e l)
    exact (integral_side_norm_ge_one x hx).trans
      ((pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun r =>
        norm_le_pi_norm (v j).val (e.symm r))
  have hkw : 2 * exponent d k * k ≤ 2 * exponent d k * k * w :=
    le_mul_of_one_le_right (by unfold exponent; positivity)
      (by exact_mod_cast (show 1 ≤ w from hw))
  have hi' := sublatticeIndexBound (reduceIntegral (m ^ k)) (lattice W).toAddSubgroup
    (relabelGroup (g γ) S) hi (relabelGroup_index (g γ) S)
  refine (Real.rpow_le_rpow_of_exponent_le hD (by linarith only [hkw] : η + 2 * exponent d k * k ≤ η + 2 * exponent d k * k * w)).trans ?_
  refine le_trans ?_ (le_trans hb ?_)
  · exact le_mul_of_one_le_right (Real.rpow_nonneg (zero_le_one.trans hD) _)
      (Finset.one_le_prod₀ fun j _ => hone j)
  · exact_mod_cast hi'


theorem moving_card_zero [Fintype G] [One G] (hD : 1 ≤ D) (hi : 0 < S.index)
    (hsmall : (S.index : ℝ) < D ^ (η + 2 * exponent d k * k)) :
    (univ.filter (fun γ : G => γ ≠ 1 ∧ moving (m := m) S g direction D η γ)).card = 0 := by
  apply Finset.card_eq_zero.mpr
  apply Finset.eq_empty_iff_forall_notMem.mpr
  intro γ hγ
  exact hsmall.not_ge (moving_index_floor hD hi (Finset.mem_filter.mp hγ).2.2)

end Q484.MovingCompare

