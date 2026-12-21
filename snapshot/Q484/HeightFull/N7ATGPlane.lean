import Q484.HeightFull.N6EuclideanFlat

namespace Q484.HeightFull
open Q484.Spectral Q484.Tensor

/-- Only distinct two-site tests are needed. The ambient member and
the scale are common to the whole configuration. -/
theorem n7ATGPlane (T : ImageTarget) (ht : T ∈ n6CompleteTargets)
    (f : ℂ → T.Y) (scale : ℝ) (hs : 0 < scale)
    (wire : ∀ a b : ℂ, a ≠ b →
      T.cost (Fin 2) ![f a, f b]
        (fun i : Fin 2 => i ∈ ({0,1} : Finset (Fin 2)) → ZMod 2)
        (fullDiagonal (({0,1} : Finset (Fin 2)) : Set (Fin 2)) (ZMod 2)) =
          scale * dist a b) :
    ∃ U ∈ n6CompleteTargets, ∃ g : ℝ × ℝ → U.Y,
      ∀ x y, U.dist (g x) (g y) = cartesianLength x y := by
  have data := (n6CompleteData T ht).full
  have eq : ∀ a b : ℂ, T.dist (f a) (f b) = scale * dist a b := by
    intro a b
    by_cases h : a = b
    · subst b
      obtain ⟨m, _, _, metric⟩ := ht.2
      letI : MetricSpace T.Y := m
      rw [metric, dist_self, dist_self, mul_zero]
    exact (data.wire (![f a, f b] : Fin 2 → T.Y) 0 1 (by decide)).symm.trans (wire a b h)
  refine ⟨T, ht, fun x => f (scale⁻¹ • (⟨x.1,x.2⟩ : ℂ)), ?_⟩
  intro x y
  rw [eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hs), ← mul_assoc, mul_inv_cancel₀ hs.ne', one_mul,
    Complex.norm_def, Complex.normSq_apply, cartesianLength]
  simp only [Complex.sub_re, Complex.sub_im, sq]

#print axioms n7ATGPlane
end Q484.HeightFull
