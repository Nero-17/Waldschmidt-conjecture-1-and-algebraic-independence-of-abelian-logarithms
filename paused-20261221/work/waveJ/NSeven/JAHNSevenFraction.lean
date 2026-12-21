import JYNSevenFraction

namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)

-- Q484, lines 4648–4649. The same denominator is used on both splittings.
theorem n7_joint_fraction_entries {I : Type} [Fintype I]
    (a : I → FractionRing S) :
    ∃ (d : S) (b : I → S), d ≠ 0 ∧ x d ≠ 0 ∧
      ∀ i, algebraMap S (FractionRing S) (b i) =
        algebraMap S (FractionRing S) d * a i ∧
        n7_hit_fraction_alg x t ht h (a i) = x (b i) / x d := by
  obtain ⟨d, B, hd, hx, hc, hv, _, _⟩ :=
    n7_fraction_stacked_entries x t ht h (Matrix.of fun i (_ : Unit) => a i)
  exact ⟨d, fun i => B i (), hd, hx, fun i => ⟨hc i (), hv i ()⟩⟩

theorem n7_two_splittings_common_denominator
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
        n7_hit_fraction_alg x t ht h (D j u v) = x (E j u v) / x d) := by
  classical
  obtain ⟨d, b, hd, hx, hb⟩ := n7_joint_fraction_entries x t ht h
    (Sum.elim (fun p : Σ i, R i × C i => A p.1 p.2.1 p.2.2)
      (fun p : Σ j, U j × V j => D p.1 p.2.1 p.2.2))
  refine ⟨d, (fun i => Matrix.of fun r c => b (.inl ⟨i, (r, c)⟩)),
    (fun j => Matrix.of fun u v => b (.inr ⟨j, (u, v)⟩)), hd, hx, ?_, ?_⟩
  · exact fun i r c => hb (.inl ⟨i, (r, c)⟩)
  · exact fun j u v => hb (.inr ⟨j, (u, v)⟩)

end Q484.Curve
