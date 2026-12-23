import Q484.Local.Replacement
import Q484.Spectral.ReindexGauge

namespace Q484.Height
open Q484.Spectral Q484.Local
variable {K I V J : Type*} [NormedField K] [Fintype I] [DecidableEq I]

theorem n17_common_correction (e : V → I ≃ I) (C : Matrix I I K)
    (A : J → Matrix I I K) :
    ∃ Cv : V → Matrix I I K, ∀ v,
      (1 - Cv v).rank = (1 - C).rank ∧
      ∀ j, (A j * C).submatrix (e v) (e v) =
        (A j).submatrix (e v) (e v) * Cv v := by
  refine ⟨fun v => C.submatrix (e v) (e v), ?_⟩
  intro v
  have h : 1 - C.submatrix (e v) (e v) =
      (1 - C).submatrix (e v) (e v) := by
    ext i j
    simp [Matrix.one_apply]
  exact ⟨by rw [h, gaugeRank_reindex],
    fun j => gaugeSubmatrixMul (e v) (e v) (e v) (A j) C⟩

theorem n17_correct (e : I ≃ I) (C L original sample lift : Matrix I I K)
    (ultra : ∀ x y : K, ‖x + y‖ ≤ max ‖x‖ ‖y‖)
    (ε R B : ℝ) (deleted corrected : ℕ)
    (hd : (L - original).rank ≤ deleted)
    (hc : (1 - C).rank ≤ corrected)
    (budget : ((deleted + corrected : ℕ) : ℝ) ≤
      B * R ^ (-(30 : ℤ)) * Fintype.card I)
    (hr : lift.rank ≤ (L - original + sample * (1 - C.submatrix e e)).rank)
    (ht : ∀ i j, ‖(original - sample) i j‖ ≤ ε)
    (hl : ∀ i j, ‖(L - original + sample * (1 - C.submatrix e e) - lift) i j‖ ≤ ε) :
    (lift.rank : ℝ) ≤ B * R ^ (-(30 : ℤ)) * Fintype.card I ∧
      ∀ i j, ‖(L - (sample * C.submatrix e e + lift)) i j‖ ≤ ε := by
  have h : 1 - C.submatrix e e = (1 - C).submatrix e e := by
    ext i j
    simp [Matrix.one_apply]
  have hcorr : (1 - C.submatrix e e).rank ≤ corrected := by
    rw [h, gaugeRank_reindex]
    exact hc
  obtain ⟨hbound,herr⟩ := replacement_bounds L original sample (C.submatrix e e) lift
    ultra ε deleted corrected hd hcorr hr ht hl
  exact ⟨(Nat.cast_le.mpr hbound).trans budget,herr⟩
end Q484.Height
