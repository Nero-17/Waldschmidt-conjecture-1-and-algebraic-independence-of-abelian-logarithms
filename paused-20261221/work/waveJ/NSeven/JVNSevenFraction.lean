import JUNSevenFraction
namespace Q484.Curve
variable {F S L ι κ : Type} [Field F] [CommRing S] [IsDomain S] [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
  (A : Matrix ι κ (FractionRing S)) (B : Matrix ι κ S) (d : S)
  (hc : ∀ i j, algebraMap S (FractionRing S) (B i j) = algebraMap S (FractionRing S) d * A i j)
include hc in
theorem n7_fraction_matrix_clear :
    B.map x = x d • A.map (n7_hit_fraction_alg x t ht h) := by
  ext i j
  change x (B i j) = x d * n7_hit_fraction_alg x t ht h (A i j)
  rw [← n7_hit_fraction_alg_apply x t ht h (B i j), hc i j,
    map_mul, n7_hit_fraction_alg_apply]
include hc in
theorem n7_fraction_matrix_recover (hd : d ≠ 0) :
    A.map (n7_hit_fraction_alg x t ht h) = (x d)⁻¹ • B.map x := by
  have hn : x d ≠ 0 := by
    intro hz
    apply hd
    apply n7_hit_trdeg_injective x t ht h
    rw [hz, map_zero]
  rw [n7_fraction_matrix_clear x t ht h A B d hc, smul_smul, inv_mul_cancel₀ hn, one_smul]
end Q484.Curve
