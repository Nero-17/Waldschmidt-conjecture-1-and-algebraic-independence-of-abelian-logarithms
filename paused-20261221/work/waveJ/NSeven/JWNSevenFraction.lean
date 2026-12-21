import JTNSevenFraction
import JVNSevenFraction
namespace Q484.Curve
variable {F S L ι κ : Type} [Field F] [CommRing S] [IsDomain S]
  [Field L] [fs : Algebra F S] [Algebra F L]
  [af : Algebra F (FractionRing S)] [@IsScalarTower F S (FractionRing S) fs.toSMul (inferInstance : Algebra S (FractionRing S)).toSMul af.toSMul]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t))
  (h : Algebra.trdeg F S ≤ 1)
  (A : Matrix ι κ (FractionRing S))
theorem n7_fraction_alg_minor_orders :
    n7_minor_orders (A.map (n7_hit_fraction_alg x t ht h)) =
      n7_minor_orders A :=
  n7_hit_fraction_minor_orders x t ht h A
theorem n7_fraction_recovered_minor_orders
    (B : Matrix ι κ S) (d : S)
    (hc : ∀ i j, algebraMap S (FractionRing S) (B i j) =
      algebraMap S (FractionRing S) d * A i j)
    (hd : d ≠ 0) :
    A.map (n7_hit_fraction_alg x t ht h) = (x d)⁻¹ • B.map x ∧
    n7_minor_orders ((x d)⁻¹ • B.map x) = n7_minor_orders A := by
  have he := n7_fraction_matrix_recover x t ht h A B d hc hd
  refine ⟨he, ?_⟩
  rw [← he]
  exact n7_fraction_alg_minor_orders x t ht h A
end Q484.Curve
