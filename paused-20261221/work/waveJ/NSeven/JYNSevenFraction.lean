import JXNSevenFraction
import JWNSevenChart
namespace Q484.Curve
variable {F S L ι κ : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  [Fintype ι] [Fintype κ]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)
  (A : Matrix ι κ (FractionRing S))

-- Q484, lines 4648–4649. One denominator for all rows and columns.
theorem n7_fraction_stacked_entries :
    ∃ (d : S) (B : Matrix ι κ S), d ≠ 0 ∧ x d ≠ 0 ∧
      (∀ i j, algebraMap S (FractionRing S) (B i j) =
        algebraMap S (FractionRing S) d * A i j) ∧
      (∀ i j, n7_hit_fraction_alg x t ht h (A i j) = x (B i j) / x d) ∧
      n7_minor_orders ((x d)⁻¹ • B.map x) = n7_minor_orders A ∧
      (A.map (n7_hit_fraction_alg x t ht h)).rank = (B.map x).rank := by
  obtain ⟨d, B, hd, hc, he, hm⟩ := n7_fraction_matrix_commonDenom_recover x t ht h A
  have hn : x d ≠ 0 := by
    intro hz
    apply hd
    apply n7_hit_trdeg_injective x t ht h
    rw [hz, map_zero]
  have hv : ∀ i j, n7_hit_fraction_alg x t ht h (A i j) = x (B i j) / x d := by
    intro i j
    have hij := congrArg (fun M : Matrix ι κ L => M i j) he
    change n7_hit_fraction_alg x t ht h (A i j) = (x d)⁻¹ * x (B i j) at hij
    rw [hij, div_eq_mul_inv, mul_comm]
  refine ⟨d, B, hd, hn, hc, hv, hm, ?_⟩
  have hr := (n7_hit_stacked_both_rank x t ht h (fun _ : ι => 1) (fun _ => d)
    (fun _ : κ => 1) (fun _ => 1) (fun _ => one_ne_zero) (fun _ => hd)
    (fun _ => one_ne_zero) (fun _ => one_ne_zero) (B.map x)).2
  rw [he]
  convert hr using 2
  ext i j
  simp [Matrix.smul_apply]
end Q484.Curve
