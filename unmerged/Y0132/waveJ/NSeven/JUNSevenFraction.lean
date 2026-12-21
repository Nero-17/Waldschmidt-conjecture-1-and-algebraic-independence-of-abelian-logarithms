import JQNSevenFraction
namespace Q484.Curve
variable {F S L : Type} [Field F] [CommRing S] [IsDomain S] [Field L] [Algebra F S] [Algebra F L]
  [Algebra F (FractionRing S)] [IsScalarTower F S (FractionRing S)]
  (x : S →ₐ[F] L) (t : S) (ht : Transcendental F (x t)) (h : Algebra.trdeg F S ≤ 1)
noncomputable def n7_hit_fraction_alg : FractionRing S →ₐ[F] L :=
  { n7_hit_fraction x t ht h with
    commutes' := by
      intro a
      change n7_hit_fraction x t ht h (algebraMap F (FractionRing S) a) = algebraMap F L a
      have he : algebraMap S (FractionRing S) (algebraMap F S a) =
          algebraMap F (FractionRing S) a := by
        simpa only [Algebra.smul_def, map_one, mul_one] using
          (smul_assoc a (1 : S) (1 : FractionRing S))
      rw [← he, n7_hit_fraction_apply, x.commutes] }
theorem n7_hit_fraction_alg_const (a : F) :
    n7_hit_fraction_alg x t ht h (algebraMap F (FractionRing S) a) = algebraMap F L a :=
  (n7_hit_fraction_alg x t ht h).commutes a
theorem n7_hit_fraction_alg_apply (a : S) :
    n7_hit_fraction_alg x t ht h (algebraMap S (FractionRing S) a) = x a :=
  n7_hit_fraction_apply x t ht h a
theorem n7_hit_fraction_alg_div (a b : S) :
    n7_hit_fraction_alg x t ht h (algebraMap S (FractionRing S) a / algebraMap S (FractionRing S) b) = x a / x b :=
  n7_hit_fraction_div x t ht h a b
theorem n7_hit_fraction_alg_ker :
    RingHom.ker (n7_hit_fraction_alg x t ht h).toRingHom = ⊥ := by
  ext z
  rw [RingHom.mem_ker, Ideal.mem_bot]
  change n7_hit_fraction x t ht h z = 0 ↔ z = 0
  constructor
  · intro hz
    apply n7_hit_fraction_injective x t ht h
    rw [hz, map_zero]
  · rintro rfl
    exact map_zero _
end Q484.Curve
