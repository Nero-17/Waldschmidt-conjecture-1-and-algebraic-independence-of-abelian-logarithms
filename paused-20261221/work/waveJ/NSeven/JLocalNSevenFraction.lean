import JYNSevenFraction
namespace Q484.Curve
variable {F S L ι κ υ : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  [Fintype ι] [Fintype κ]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)
  (A : Matrix ι κ (FractionRing S))

theorem n7_fraction_stacked_local_bounds (v : υ → AbsoluteValue L ℝ) :
    ∃ (d : S) (B : Matrix ι κ S), d ≠ 0 ∧ x d ≠ 0 ∧
      (∀ i j, algebraMap S (FractionRing S) (B i j) =
        algebraMap S (FractionRing S) d * A i j) ∧
      (∀ i j, n7_hit_fraction_alg x t ht h (A i j) = x (B i j) / x d) ∧
      (∀ w i j, v w (n7_hit_fraction_alg x t ht h (A i j)) =
        v w (x (B i j)) / v w (x d)) ∧
      ((∀ w i j, v w (x (B i j)) ≤ 1) →
        ∀ w i j, v w (n7_hit_fraction_alg x t ht h (A i j)) ≤ (v w (x d))⁻¹) := by
  obtain ⟨d, B, hd, hn, hc, hv, _, _⟩ := n7_fraction_stacked_entries x t ht h A
  have he : ∀ w i j, v w (n7_hit_fraction_alg x t ht h (A i j)) =
      v w (x (B i j)) / v w (x d) := by
    intro w i j
    rw [hv, map_div₀]
  refine ⟨d, B, hd, hn, hc, hv, he, ?_⟩
  intro hb w i j
  rw [he, ← one_div]
  exact div_le_div_of_nonneg_right (hb w i j) ((v w).nonneg _)
end Q484.Curve
