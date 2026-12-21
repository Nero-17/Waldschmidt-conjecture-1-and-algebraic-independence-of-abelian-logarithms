import JAHNSevenFraction
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)

theorem actual_seven_common_local_bounds
    {I J : Type} [Fintype I] [Fintype J]
    {R C : I → Type} {U V : J → Type}
    [∀ i, Fintype (R i)] [∀ i, Fintype (C i)]
    [∀ j, Fintype (U j)] [∀ j, Fintype (V j)]
    (A : ∀ i, Matrix (R i) (C i) (FractionRing S))
    (D : ∀ j, Matrix (U j) (V j) (FractionRing S)) :
    ∃ (d : S) (B : ∀ i, Matrix (R i) (C i) S)
        (E : ∀ j, Matrix (U j) (V j) S), d ≠ 0 ∧ x d ≠ 0 ∧
      (∀ i r c, algebraMap S (FractionRing S) (B i r c) =
        algebraMap S (FractionRing S) d * A i r c ∧
        n7_hit_fraction_alg x t ht h (A i r c) = x (B i r c) / x d) ∧
      (∀ j u v, algebraMap S (FractionRing S) (E j u v) =
        algebraMap S (FractionRing S) d * D j u v ∧
        n7_hit_fraction_alg x t ht h (D j u v) = x (E j u v) / x d) ∧
      ∀ v : AbsoluteValue L ℝ,
        (∀ i r c, v (x (B i r c)) ≤ 1 →
          v (n7_hit_fraction_alg x t ht h (A i r c)) ≤ (v (x d))⁻¹) ∧
        (∀ j u w, v (x (E j u w)) ≤ 1 →
          v (n7_hit_fraction_alg x t ht h (D j u w)) ≤ (v (x d))⁻¹) := by
  obtain ⟨d, B, E, hd, hx, hB, hE⟩ := n7_two_splittings_common_denominator x t ht h A D
  refine ⟨d, B, E, hd, hx, hB, hE, ?_⟩
  intro v
  constructor
  · intro i r c hb
    rw [(hB i r c).2, map_div₀, ← one_div]
    exact div_le_div_of_nonneg_right hb (v.nonneg _)
  · intro j u w he
    rw [(hE j u w).2, map_div₀, ← one_div]
    exact div_le_div_of_nonneg_right he (v.nonneg _)
end Q484.Curve
