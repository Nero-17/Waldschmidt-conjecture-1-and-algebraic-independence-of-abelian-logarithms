import JWNSevenFraction
namespace Q484.Curve
variable {F S L ι κ : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  [Fintype ι] [Fintype κ]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)
  (A : Matrix ι κ (FractionRing S))

theorem n7_fraction_matrix_commonDenom :
    ∃ (d : S) (B : Matrix ι κ S), d ≠ 0 ∧
      ∀ i j, algebraMap S (FractionRing S) (B i j) =
        algebraMap S (FractionRing S) d * A i j := by
  classical
  obtain ⟨d, hd⟩ := IsLocalization.exist_integer_multiples
    (nonZeroDivisors S) Finset.univ (fun p : ι × κ => A p.1 p.2)
  have hn : ∀ i j, ∃ b : S, algebraMap S (FractionRing S) b =
      algebraMap S (FractionRing S) d.val * A i j := by
    intro i j
    obtain ⟨b, hb⟩ := hd (i, j) (Finset.mem_univ _)
    rw [Algebra.smul_def] at hb
    exact ⟨b, hb⟩
  choose B hB using hn
  exact ⟨d.val, Matrix.of B, nonZeroDivisors.ne_zero d.property, hB⟩

theorem n7_fraction_matrix_commonDenom_recover :
    ∃ (d : S) (B : Matrix ι κ S), d ≠ 0 ∧
      (∀ i j, algebraMap S (FractionRing S) (B i j) =
        algebraMap S (FractionRing S) d * A i j) ∧
      A.map (n7_hit_fraction_alg x t ht h) = (x d)⁻¹ • B.map x ∧
      n7_minor_orders ((x d)⁻¹ • B.map x) = n7_minor_orders A := by
  obtain ⟨d, B, hd, hc⟩ := n7_fraction_matrix_commonDenom A
  exact ⟨d, B, hd, hc, n7_fraction_recovered_minor_orders x t ht h A B d hc hd⟩
end Q484.Curve
