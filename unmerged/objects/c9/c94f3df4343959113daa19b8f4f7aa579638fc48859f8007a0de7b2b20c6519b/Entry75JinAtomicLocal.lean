import Q484.HeightGrid.SeriesCut
import Q484.Tensor.LocalPath

namespace Q484.HeightGrid
open Q484.Tensor Q484.Crystal Q484.Readout MvPolynomial
variable {I J F K T : Type} [Field F] [NormedField K] [IsUltrametricDist K] [CompleteSpace K]

theorem entry75JinAtomicLocal (S : MarkSeries I J F T) (c : I → F) (cut : ℕ)
    (σ : F →+* K) (x : MarkParam I J → K)
    (B r δ : ℝ) (hB : 0 ≤ B) (hr : 0 ≤ r) (hr' : r < 1)
    (R : MarkParam I J → ℝ) (pos : ∀ j, 0 ≤ R j)
    (hx : ∀ j, ‖x (.inl j)‖ ≤ R (.inl j) * r)
    (hc : ∀ i, ‖σ (c i)‖ ≤ R (.inr i) * r)
    (hj : ∀ n, ∀ b ∈ S.terms n, ‖eval x (MvPolynomial.map σ (S.jet n b))‖ *
      ∏ j, R (S.index n b j) ≤ B)
    (a : F) (p : MvPolynomial (MarkParam I J) F)
    (ha : σ a = ∑' n, eval x (MvPolynomial.map σ (S.layer c n)))
    (hp : p = jetCut (S.layer c) cut)
    (unit : B ≤ 1 ∨ ‖σ a‖ ≤ 1)
    (tail : B * r ^ (cut+1) ≤ min δ 1) :
    localPair 1 δ (σ a) (eval x (MvPolynomial.map σ p)) := by
  subst p
  have h := S.trunc_error c cut IsUltrametricDist.norm_add_le_max σ x B r hB hr hr' R pos hx hc hj
  dsimp only at h
  rw [← ha] at h
  have hu := unit.elim (fun hb => h.2.trans hb) id
  have he := h.1.trans tail
  refine ⟨hu, ?_, he.trans (min_le_left _ _)⟩
  set b := eval x (MvPolynomial.map σ (jetCut (S.layer c) cut))
  have hm := IsUltrametricDist.norm_add_le_max (σ a) (-(σ a - b))
  rw [norm_neg, ← sub_eq_add_neg, sub_sub_cancel] at hm
  exact hm.trans (max_le hu (he.trans (min_le_right _ _)))

#print axioms entry75JinAtomicLocal
end Q484.HeightGrid
